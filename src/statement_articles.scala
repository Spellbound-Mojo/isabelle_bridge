package isabelle.isabelle_bridge

import isabelle._
import scala.collection.mutable

/** Audited native declarations and tier-1 statements, one self-contained article per theory. */
private[isabelle_bridge] object Statement_Articles {
  import Statement_Syntax._
  case class Measurement(theory: String, theorems: Int, bytes: Long, seconds: Double)
  case class Proofs(required: Map[String, Set[String]],
    emit: (String, Article_Writer.Writer) => List[Source], share: Boolean = true)

  private val mapped_types = Set("prop", "HOL.bool", "fun", "itself", "Set.set", "Nat.ind")
  private val mapped_constants = Set("HOL.The", "Set.Collect", "Set.member", "Nat.Suc_Rep", "Nat.Zero_Rep")
  private def operator(name: String): String = name match {
    case "fun" => "->"
    case "prop" | "HOL.bool" => "bool"
    case "itself" => "core.itself"
    case _ => name
  }
  private def sort(s: Term.Sort): List[String] = s.filterNot(_ == "HOL.type").distinct.sorted

  /** Preserve the native witness while exposing its representation value to defineTypeOp. */
  def typedef_witness(representation: Typ, parameters: List[Type_Variable], witness: Statement): Statement = {
    if (parameters.map(_.variable).distinct.size != parameters.size ||
        !witness.formula.types.toSet.subsetOf(parameters.toSet))
      error("Typedef witness parameters disagree with native declaration: " + witness.source.theorem +
        "; native=" + parameters.mkString(",") + "; witness=" + witness.formula.types.mkString(","))
    val builder = new Builder(depth => if (depth > 512) error("Type witness depth limit"))
    val application = witness.formula.term match {
      case App(App(member @ Constant(Imported("Set.member"), _, _), value, _), set, Prop) =>
        if (value.typ != representation)
          error("Typedef witness disagrees with native representation type: " + witness.source.theorem)
        val predicate = Abs(representation,
          builder.apply(builder.apply(builder.shift(member, 1), Bound(0, representation)),
            builder.shift(set, 1)))
        App(predicate, value, Prop)
      case term @ App(_, value, Prop) if value.typ == representation => term
      case _ => error("Typedef witness disagrees with native representation type: " + witness.source.theorem)
    }
    // HOL typedefs may declare parameters absent from their representation and
    // predicate. Retain them in raw syntax without changing the proposition:
    // (lambda f:a->a. P x) (lambda y:a. y) beta-converts to P x. The checked
    // article reader preserves erased parameters with its proved truth guard.
    val App(predicate, value, Prop) = application: @unchecked
    val body = builder.apply(builder.shift(predicate, 1), Bound(0, representation))
    val retained = parameters.filterNot(witness.formula.types.contains).foldRight(body) { (p, b) =>
      App(Abs(Arrow(p, p), builder.shift(b, 1)), Abs(p, Bound(0, p)), Prop)
    }
    witness.copy(formula = Formula(parameters, App(Abs(representation, retained), value, Prop)))
  }

  private def source_json(s: Source): JSON.Object.T = JSON.Object(
    "prover" -> s.prover, "release" -> s.release, "session" -> s.session,
    "theory" -> s.theory, "theorem" -> s.theorem,
    "position" -> s.position.map { case (k, v) => JSON.Object(k -> v) })

  def write(native: Export_Theory.Session, plan: Definition_Plan.Result,
    audit: Derivation_Audit.Result, selected: Set[String], output: Path,
    proofs: Option[Proofs] = None,
    signature: Option[Translate.Signature] = None): List[Measurement] = {
    if (!selected.subsetOf(plan.theories.map(_.name).toSet)) error("Unknown selected export theory")
    val translator = new Translate.Translator(signature.getOrElse(Translate.Signature.from_theories(native.theories)))
    val scopes = mutable.Map.empty[String, Set[String]]
    for (t <- native.theories) scopes(t.name) = Set(t.name) ++ t.parents.flatMap(scopes)
    val audits = native.theories.map(t => t.name -> audit.validate(t)).toMap
    val names = Native_Names(plan)
    val directory = output + Path.basic(native.name)
    Isabelle_System.make_directory(directory)
    plan.theories.filter(t => selected(t.name)).map { theory =>
      val started = System.nanoTime()
      val writer = new Article_Writer.Writer(if (proofs.isDefined) 3 else 2, names, share = proofs.forall(_.share))
      val scope = scopes(theory.name)
      val parents = native.theories.filter(t => scope(t.name))
      val relations = parents.flatMap(t => t.classrel.filter(r =>
        r.class1 != "HOL.type" && r.class2 != "HOL.type").map(t.name -> _))
      // Universal HOL.type rows must be actual arity declarations, not
      // merely available witness schemes. They supply the weakest domain
      // shared by otherwise unrelated classes such as finite and equal.
      val arities = parents.flatMap(t => t.arities.map(t.name -> _))
      val required = mutable.Set.empty[String]
      val pending = mutable.Stack.empty[String]
      if (theory.accepted.nonEmpty) {
        pending.pushAll(theory.definitions.map(_.id))
        proofs.foreach(p => pending.pushAll(p.required.getOrElse(theory.name, Set.empty)))
        pending.pushAll(plan.nodes.values.filter(n => n.kind == "class_definition" && scope(n.source.theory)).map(_.id))
        for ((_, a) <- arities) pending.pushAll(Definition_Plan.prop_refs(a.prop))
      }
      while (pending.nonEmpty) {
        val id = pending.pop()
        if (required.add(id)) {
          val n = plan.nodes.getOrElse(id, error("Missing declaration for article: " + id))
          if (!scope(n.source.theory)) error("Article declaration outside native scope: " + id)
          if (n.witness.exists(_.oracles.nonEmpty)) error("Unsafe article declaration witness: " + id)
          pending.pushAll(n.dependencies)
          if (proofs.isDefined) pending.pushAll(plan.nodes.values.filter(m =>
            m.kind == "instance_definition" && scope(m.source.theory) &&
              m.equation.exists(e => "constant:" + e.definition.name == id)).map(_.id))
        }
      }
      val nodes = required.toList.sorted.map(plan.nodes)
      val graph = nodes.foldLeft(Graph.string[Definition_Plan.Node])((g, n) => g.new_node(n.id, n))
      val order = nodes.foldLeft(graph)((g, n) =>
        n.dependencies.foldLeft(g)((h, d) => h.add_edge_acyclic(d, n.id))).topological_order
      val edges = mutable.Map.empty[String, Set[String]]
      def below(sub: String, sup: String): Boolean = {
        val seen = mutable.Set.empty[String]
        val todo = mutable.Stack(sub)
        while (todo.nonEmpty) {
          val c = todo.pop()
          if (c == sup) return true
          if (seen.add(c)) todo.pushAll(edges.getOrElse(c, Set.empty))
        }
        false
      }
      def statement(source: Source, prop: Export_Theory.Prop): Statement =
        Statement(source, translator.proposition(prop), Nil, Nil)
      var foundation_count = 0
      var definition_count = 0
      var relation_count = 0
      var arity_count = 0
      for (id <- order) {
        val n = plan.nodes(id)
        val symbol = id.substring(id.indexOf(':') + 1)
        n.kind match {
          case "type_abbreviation" | "logical_definition" | "core_symbol" => ()
          case "type_declaration" =>
            if (!mapped_types(symbol)) {
              val parameters = n.type_declaration.get.args.map(a => Type_Variable(Variable(a), Nil))
              writer.type_declaration(symbol, parameters); definition_count += 1
            }
          case "type_definition" =>
            val d = n.type_definition.get
            if (!mapped_types(d.name)) {
              val parameters = d.abs_type match {
                case Term.Type(_, args) => args.map(t => translator.typ(t) match {
                  case p: Type_Variable => p
                  case _ => error("Nonschematic typedef parameter: " + d.name)
                })
                case _ => error("Malformed native typedef result: " + d.name)
              }
              writer.type_definition(d.name, d.abs_name, d.rep_name, parameters,
                typedef_witness(translator.typ(d.rep_type), parameters,
                  statement(n.source.copy(theorem = n.source.theorem + ".inhabited"), n.witness.get.concrete)))
              definition_count += 1
            }
          case "constant_definition" =>
            if (!mapped_constants(symbol)) {
              writer.definition(symbol, translator.definition(n.equation.get)); definition_count += 1
            }
          case "constant_abbreviation" =>
            val d = n.constant_declaration.get
            writer.definition(symbol, translator.expression(d.abbrev.get)); definition_count += 1
          case "constant_declaration" | "overloaded_constant" =>
            if (!mapped_constants(symbol)) {
              writer.constant_declaration(symbol, translator.typ(n.constant_declaration.get.typ),
                overloaded = n.kind == "overloaded_constant"); definition_count += 1
            }
          case "instance_definition" =>
            val e = n.equation.get
            val args = e.head match {
              case Term.Const(_, ts) => ts.map(translator.typ)
              case _ => error("Malformed overloaded definition head: " + id)
            }
            writer.instance_definition(e.definition.name, args, translator.definition(e))
            definition_count += 1
          case "class_definition" if symbol == "HOL.type" => ()
          case "class_definition" =>
            val e = n.equation.getOrElse(error("Class has no native predicate definition: " + symbol))
            // Split only explicit conjunction prefixes, so the remaining
            // native axiom stays exact (including a final class predicate).
            def split(t: Term.Term): (List[String], Term.Term) = t match {
              case Term.App(Term.App(Term.Const("Pure.conjunction", Nil), Term.OFCLASS(_, c)), rest) =>
                val (cs, ax) = split(rest); (c :: cs, ax)
              case _ => (Nil, t)
            }
            val (supers, axiom) = split(e.rhs)
            writer.class_definition(symbol, supers, n.class_declaration.get.params.map(_._1),
              translator.definition(e.copy(rhs = axiom)))
            edges(symbol) = supers.toSet
            definition_count += 1
          case "foundation" | "universal_type_arity" =>
            writer.statement(statement(n.source, n.axiom.get)); foundation_count += 1
          case _ => error("Unsupported declaration-plan node: " + n.kind)
        }
      }
      if (theory.accepted.nonEmpty) {
        for ((at, r) <- relations if !below(r.class1, r.class2)) {
          val key = Derivation_Audit.Sort_Key("classrel", r.class1, Nil, r.class2)
          val witness = audits(at).sorts(key)
          if (witness.oracles.nonEmpty) error("Oracle in class-relation witness: " + key)
          val src = Source("Isabelle", plan.release, plan.sessions(at), at,
            "classrel." + r.class1 + "." + r.class2, Nil)
          writer.class_relation(r.class1, r.class2, statement(src, witness.prop))
          edges(r.class1) = edges.getOrElse(r.class1, Set.empty) + r.class2
          relation_count += 1
        }
        val class_names = parents.flatMap(_.classes.map(_.name)).distinct
        val ranks = class_names.map(c => c -> class_names.count(below(c, _))).toMap
        val established = mutable.ListBuffer.empty[(String, List[List[String]], String)]
        val ordered_arities = arities.sortBy { case (_, a) =>
          (ranks(a.codomain), a.type_name, a.codomain, a.domain.map(_.mkString(",")).mkString(";"))
        }
        for ((at, a) <- ordered_arities) {
          val key = Derivation_Audit.Sort_Key("arity", a.type_name, a.domain, a.codomain)
          val witness = audits(at).sorts(key)
          if (witness.oracles.nonEmpty) error("Oracle in arity witness: " + key)
          val src = Source("Isabelle", plan.release, plan.sessions(at), at,
            "arity." + a.type_name + "." + a.codomain, Nil)
          val ctor = operator(a.type_name)
          val domain = a.domain.map(sort)
          val covered = established.exists { case (old_ctor, old_domain, old_class) =>
            ctor == old_ctor && below(old_class, a.codomain) && domain.size == old_domain.size &&
              domain.zip(old_domain).forall { case (have, need) => need.forall(c => have.exists(below(_, c))) }
          }
          if (!covered) {
            writer.instance(ctor, domain, a.codomain, statement(src, witness.prop))
            established += ((ctor, domain, a.codomain))
            arity_count += 1
          }
          // Every native row is independently checked, including consequences
          // already supplied by a stronger instance or weaker argument sorts.
          val args = a.domain.zipWithIndex.map { case (s, i) => Term.TFree("'arity" + i, s) }
          writer.membership(translator.typ(Term.Type(a.type_name, args)), a.codomain)
        }
      }
      val citations = proofs match {
        case Some(p) => p.emit(theory.name, writer)
        case None =>
          for (entity <- theory.accepted) writer.statement(translator.theorem(plan.sessions(theory.name), theory.name, entity))
          Nil
      }
      val text = writer.result
      val bytes = text.getBytes(java.nio.charset.StandardCharsets.UTF_8).length.toLong
      val seconds = (System.nanoTime() - started) / 1e9
      val report = JSON.Object("release" -> plan.release, "session" -> native.name, "theory" -> theory.name,
        "tier" -> (if (proofs.isDefined) "proofs" else "statements"), "self_contained" -> true,
        "dictionary_sharing" -> writer.sharing.map(_.json).orNull,
        "proof_citations" -> citations.map(source_json),
        "theorem_sources" -> theory.accepted.map(e => source_json(
          Source("Isabelle", plan.release, plan.sessions(theory.name), theory.name, e.name, e.pos))),
        "theorems_written" -> theory.accepted.map(_.name), "definitions" -> definition_count,
        "foundation_exports" -> foundation_count, "class_relations" -> relation_count, "arities" -> arity_count,
        "checked_native_arities" -> (if (theory.accepted.nonEmpty) arities.size else 0),
        "excluded" -> theory.excluded.map(e => JSON.Object("source" -> source_json(e.source),
          "oracles" -> e.oracles, "unsupported_axioms" -> e.axioms.map(source_json),
          "unsafe_declarations" -> e.declarations)), "article_bytes" -> bytes, "export_seconds" -> seconds)
      File.write(directory + Path.basic(theory.name + ".art"), text)
      File.write(directory + Path.basic(theory.name + ".json"), JSON.Format(report) + "\n")
      Measurement(theory.name, theory.accepted.size, bytes, seconds)
    }
  }
}
