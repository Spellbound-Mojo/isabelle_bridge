package isabelle.isabelle_bridge

import isabelle._
import scala.collection.mutable

/** I1.3's private declaration schedule. Native equations and instance patterns
  * are retained for the I1.4/I2 writers; nothing here admits an axiom. */
private[isabelle_bridge] object Definition_Plan {
  import Statement_Syntax.Source

  case class Equation(definition: Export_Theory.Constdef, prop: Export_Theory.Prop,
    head: Term.Term, arguments: List[Term.Term], rhs: Term.Term)

  case class Node(id: String, kind: String, source: Source, dependencies: Set[String],
    equation: Option[Equation] = None,
    type_declaration: Option[Export_Theory.Type] = None,
    constant_declaration: Option[Export_Theory.Const] = None,
    class_declaration: Option[Export_Theory.Class] = None,
    description_definition: Option[Statement_Syntax.Definition] = None,
    type_definition: Option[Export_Theory.Typedef] = None,
    axiom: Option[Export_Theory.Prop] = None,
    witness: Option[Derivation_Audit.Witness] = None)

  case class Exclusion(source: Source, oracles: List[String],
    axioms: List[Source], declarations: List[String])
  case class Theory(name: String, definitions: List[Node],
    accepted: List[Export_Theory.Entity[Export_Theory.Thm]], excluded: List[Exclusion],
    unsupported_axioms: List[Source], seconds: Double)
  case class Result(release: String, session: String, sessions: Map[String, String], nodes: Map[String, Node],
    theories: List[Theory], seconds: Double) {
    def write_report(path: Path, own: Set[String], read_seconds: Double): Unit = {
      def source(s: Source): JSON.Object.T = JSON.Object("prover" -> s.prover,
        "release" -> s.release, "session" -> s.session, "theory" -> s.theory,
        "name" -> s.theorem, "position" -> s.position.map { case (k, v) => JSON.Object(k -> v) })
      val rows = theories.filter(t => own(t.name)).map { t =>
        JSON.Object("theory" -> t.name, "plan_seconds" -> t.seconds,
          "accepted" -> t.accepted.size,
          "unsupported_axioms" -> t.unsupported_axioms.map(source),
          "definitions" -> t.definitions.map { n =>
            JSON.Object("id" -> n.id, "kind" -> n.kind, "source" -> source(n.source),
              "dependencies" -> n.dependencies.toList.sorted,
              "choice_description_definition" -> n.description_definition.isDefined,
              "witness" -> n.witness.map(w => JSON.Object(
                "role" -> "typedef_inhabited", "type" -> w.type_name,
                "source" -> source(n.source), "dependencies" -> w.dependencies,
                "oracles" -> w.oracles, "statement_digest" -> Derivation_Audit.digest(w.prop))).orNull)
          },
          "excluded" -> t.excluded.map(e => JSON.Object("source" -> source(e.source),
            "oracles" -> e.oracles, "unsupported_axioms" -> e.axioms.map(source),
            "unsafe_declarations" -> e.declarations)))
      }
      Isabelle_System.make_directory(path.dir)
      File.write(path, JSON.Format(JSON.Object("release" -> release, "session" -> session,
        "native_read_seconds" -> read_seconds, "plan_seconds" -> seconds,
        "theories" -> rows)) + "\n")
    }
  }

  private def type_id(name: String) = "type:" + name
  private def const_id(name: String) = "constant:" + name
  private def class_id(name: String) = "class:" + name

  def type_refs(ty: Term.Typ): Set[String] = ty match {
    case Term.Type(n, args) => args.flatMap(type_refs).toSet + type_id(n)
    case Term.TFree(_, sort) => sort.filterNot(_ == "HOL.type").map(class_id).toSet
    case Term.TVar(_, sort) => sort.filterNot(_ == "HOL.type").map(class_id).toSet
  }
  private def refs(t: Term.Term): Set[String] = t match {
    case Term.Const(n, args) => args.flatMap(type_refs).toSet + const_id(n)
    case Term.Free(_, ty) => type_refs(ty)
    case Term.Var(_, ty) => type_refs(ty)
    case Term.Bound(_) => Set.empty
    case Term.Abs(_, ty, body) => type_refs(ty) ++ refs(body)
    case Term.App(f, x) => refs(f) ++ refs(x)
    case Term.OFCLASS(ty, cls) => type_refs(ty) + class_id(cls)
  }
  def prop_refs(p: Export_Theory.Prop): Set[String] =
    refs(p.term) ++ p.args.flatMap(a => type_refs(a._2)) ++
      p.typargs.flatMap(a => a._2.filterNot(_ == "HOL.type").map(class_id))

  private def spine(t: Term.Term): (Term.Term, List[Term.Term]) = t match {
    case Term.App(f, x) => val (h, args) = spine(f); (h, args ::: List(x))
    case _ => (t, Nil)
  }
  private def equation(d: Export_Theory.Constdef, p: Export_Theory.Prop): Equation = p.term match {
    case Term.App(Term.App(Term.Const("Pure.eq", _), lhs), rhs) =>
      val (head, args) = spine(lhs)
      head match {
        case Term.Const(name, _) if name == d.name =>
        case Term.OFCLASS(_, cls) if d.name == cls + "_class" =>
        case _ => error("Definition head disagrees with native metadata: " + d.axiom_name)
      }
      Equation(d, p, head, args, rhs)
    case _ => error("Unsupported native definition equation: " + d.axiom_name)
  }
  private def generic(e: Equation): Boolean = e.head match {
    case Term.Const(_, args) =>
      args.forall(_.isInstanceOf[Term.TFree]) && args.distinct.size == args.size
    case _ => false
  }

  // Universal type membership is a definitional consequence, never a new assumption.
  private def universal_arity(t: Term.Term): Boolean = t match {
    case Term.OFCLASS(_, "HOL.type") => true
    case Term.App(Term.App(Term.Const("Pure.imp", Nil), a), b) =>
      universal_arity(a) && universal_arity(b)
    case _ => false
  }
  private def arity_result(t: Term.Term): Option[(String, Int)] = t match {
    case Term.App(Term.App(Term.Const("Pure.imp", Nil), _), b) => arity_result(b)
    case Term.OFCLASS(Term.Type(name, args), "HOL.type") => Some((name, args.size))
    case _ => None
  }

  private val logical = Set("Pure.eq", "Pure.imp", "Pure.all", "Pure.type", "HOL.Trueprop",
    "HOL.eq", "HOL.implies", "HOL.All", "HOL.True", "HOL.False", "HOL.conj", "HOL.disj",
    "HOL.Not", "HOL.Ex", "HOL.Ex1", "HOL.If", "HOL.The", "Hilbert_Choice.Eps")

  def build(native: Export_Theory.Session, audit: Derivation_Audit.Result,
    sessions: Map[String, String]): Result = {
    val started = System.nanoTime()
    val release = Isabelle_System.getenv("ISABELLE_NAME")
    if (release != "Isabelle2025-2") error("Unsupported definition-planning release")
    val theories = native.theories
    if (sessions.keySet != theories.map(_.name).toSet || sessions.values.exists(_.isEmpty))
      error("Incomplete native theory ownership")
    val audited = theories.map(t => t.name -> audit.validate(t)).toMap
    val by_theory = theories.map(t => t.name -> t).toMap
    for (t <- theories; parent <- t.parents if !by_theory.contains(parent))
      error("Missing parent theory for definition planning: " + parent)
    val foundations = Library.trim_split_lines(File.read(
      Bridge_Tool.home + Path.explode("src/foundation_axioms.tsv")))
      .filterNot(_.startsWith("#")).map { line =>
        line.split("\t", -1).toList match {
          case List(theory, name, hash) => (theory, name) -> hash
          case _ => error("Malformed pinned foundation table")
        }
      }.toMap
    def source(theory: String, name: String, pos: Position.T): Source =
      Source("Isabelle", release, sessions(theory), theory, name, pos)

    val axioms = theories.flatMap(t => t.axioms.map(a => a.name -> (t.name, a))).toMap
    val equations = theories.flatMap(t => t.constdefs.map { d =>
      val (owner, axiom) = axioms.getOrElse(d.axiom_name, error("Missing definition axiom: " + d.axiom_name))
      if (owner != t.name) error("Definition axiom belongs to another theory: " + d.axiom_name)
      (t.name, axiom, equation(d, axiom.the_content.prop))
    })
    val definitions = equations.groupBy(_._3.definition.name)
    val typedefs = theories.flatMap(t => t.typedefs.map(d => d.name -> (t.name, d))).toMap
    val class_defs = equations.collect { case (t, a, e @ Equation(_, _, Term.OFCLASS(_, cls), _, _)) =>
      cls -> (t, a, e) }.toMap
    val aliases = mutable.Map.empty[String, String]
    for ((name, (_, d)) <- typedefs) {
      aliases(const_id(d.rep_name)) = type_id(name)
      aliases(const_id(d.abs_name)) = type_id(name)
    }
    for ((cls, (_, _, e)) <- class_defs) aliases(const_id(e.definition.name)) = class_id(cls)
    def resolve(id: String): String = aliases.getOrElse(id, id)
    val nodes = mutable.LinkedHashMap.empty[String, Node]
    def add(n: Node): Unit = {
      if (nodes.contains(n.id)) error("Duplicate declaration in plan: " + n.id)
      val deps = n.dependencies.map(resolve)
      val bound = n.kind == "type_definition" || n.kind == "class_definition"
      nodes(n.id) = n.copy(dependencies = if (bound) deps - n.id else deps)
    }

    for (t <- theories; ty <- t.types) {
      val declaration = ty.the_content
      val id = type_id(ty.name)
      typedefs.get(ty.name) match {
        case Some((owner, d)) =>
          val (at, axiom) = axioms.getOrElse(d.axiom_name, error("Missing typedef axiom: " + d.axiom_name))
          if (owner != at) error("Typedef axiom owner mismatch")
          val witness = audited(owner).witnesses(d.axiom_name)
          add(Node(id, "type_definition", source(owner, axiom.name, axiom.pos),
            prop_refs(axiom.the_content.prop) ++ prop_refs(witness.prop),
            type_declaration = Some(declaration), type_definition = Some(d),
            axiom = Some(axiom.the_content.prop), witness = Some(witness)))
        case None =>
          add(Node(id, if (declaration.abbrev.isDefined) "type_abbreviation" else "type_declaration",
            source(t.name, ty.name, ty.pos), declaration.abbrev.map(type_refs).getOrElse(Set.empty),
            type_declaration = Some(declaration)))
      }
    }
    val class_parameters = theories.flatMap(_.classes.flatMap(_.the_content.params.map(_._1))).toSet
    for (t <- theories; c <- t.consts if !aliases.contains(const_id(c.name))) {
      val declaration = c.the_content
      val ds = definitions.getOrElse(c.name, Nil)
      val ordinary = ds match { case List((owner, ax, e)) if generic(e) => Some((owner, ax, e)); case _ => None }
      ordinary match {
        case Some((owner, ax, e)) =>
          add(Node(const_id(c.name), if (logical(c.name)) "logical_definition" else "constant_definition",
            source(owner, ax.name, ax.pos), refs(e.rhs) ++ type_refs(declaration.typ) ++
              e.prop.typargs.flatMap(a => a._2.filterNot(_ == "HOL.type").map(class_id)),
            equation = Some(e), constant_declaration = Some(declaration)))
        case None =>
          add(Node(const_id(c.name), if (logical(c.name)) "core_symbol" else if (ds.nonEmpty || class_parameters(c.name)) "overloaded_constant"
            else if (declaration.abbrev.isDefined) "constant_abbreviation" else "constant_declaration",
            source(t.name, c.name, c.pos), type_refs(declaration.typ) ++
              declaration.abbrev.map(refs).getOrElse(Set.empty), constant_declaration = Some(declaration),
            description_definition = if (c.name == "HOL.The")
              Some(Statement_Syntax.description_definition(new Statement_Syntax.Builder(_ => ()))) else None))
          for ((owner, ax, e) <- ds) {
            add(Node("instance:" + ax.name, "instance_definition", source(owner, ax.name, ax.pos),
              prop_refs(e.prop), equation = Some(e)))
          }
      }
    }
    for (t <- theories; cls <- t.classes) {
      val content = cls.the_content
      val definition = class_defs.get(cls.name)
      val s = definition.map { case (owner, ax, _) => source(owner, ax.name, ax.pos) }
        .getOrElse(source(t.name, cls.name, cls.pos))
      add(Node(class_id(cls.name), "class_definition", s,
        definition.map(e => refs(e._3.rhs)).getOrElse(Set.empty) ++
          content.params.flatMap(p => type_refs(p._2) + const_id(p._1)) ++ content.axioms.flatMap(prop_refs),
        equation = definition.map(_._3), class_declaration = Some(content)))
    }

    val unsupported = mutable.Map.empty[String, List[Source]]
    for (t <- theories) {
      val definitional = (t.constdefs.map(_.axiom_name) ::: t.typedefs.map(_.axiom_name)).toSet
      val unknown = t.axioms.filterNot { a =>
        if (definitional(a.name)) true
        else {
          val pinned = foundations.get((t.name, a.name))
          if (pinned.exists(_ != Derivation_Audit.digest(a.the_content.prop)))
            error("Pinned foundation statement mismatch: " + a.name)
          val arity = universal_arity(a.the_content.prop.term) &&
            t.arities.exists(r => r.codomain == "HOL.type" &&
              arity_result(a.the_content.prop.term).contains((r.type_name, r.domain.size)))
          if (pinned.isDefined || arity) {
            add(Node("axiom:" + a.name, if (pinned.isDefined) "foundation" else "universal_type_arity",
              source(t.name, a.name, a.pos), prop_refs(a.the_content.prop), axiom = Some(a.the_content.prop)))
            true
          }
          else false
        }
      }.map(a => source(t.name, a.name, a.pos))
      unsupported(t.name) = (unknown ::: t.parents.flatMap(unsupported)).distinct.sortBy(_.theorem)
    }

    for (n <- nodes.values; dep <- n.dependencies if !nodes.contains(dep))
      error("Missing declaration " + dep + " required by " + n.id)
    // A node depends on declarations, not on every instance of an overloaded
    // symbol. Instance patterns remain native for I2's defineInstance checks.
    val graph = nodes.values.foldLeft(Graph.string[Node])((g, n) => g.new_node(n.id, n))
    val ordered = nodes.values.foldLeft(graph) { (g, n) =>
      n.dependencies.foldLeft(g)((g1, dep) => g1.add_edge_acyclic(dep, n.id))
    }.topological_order
    val instance_nodes = nodes.values.filter(_.kind == "instance_definition").toList
      .groupBy(n => const_id(n.equation.get.definition.name))
    val ancestor_cache = mutable.Map.empty[String, Set[String]]
    for (t <- theories) ancestor_cache(t.name) = Set(t.name) ++ t.parents.flatMap(ancestor_cache)

    def closure(initial: Set[String], scope: Set[String]): Set[String] = {
      val seen = mutable.Set.empty[String]
      val pending = mutable.Stack.from(initial.map(resolve))
      while (pending.nonEmpty) {
        val id = pending.pop()
        if (seen.add(id)) {
          val node = nodes.getOrElse(id, error("Unknown declaration required by statement: " + id))
          if (!scope(node.source.theory)) error("Declaration outside source theory: " + id)
          pending.pushAll(node.dependencies)
          pending.pushAll(instance_nodes.getOrElse(id, Nil).filter(n => scope(n.source.theory)).map(_.id))
        }
      }
      seen.toSet
    }

    val reports = theories.map { t =>
      val begin = System.nanoTime()
      val scope = ancestor_cache(t.name)
      val accepted = mutable.ListBuffer.empty[Export_Theory.Entity[Export_Theory.Thm]]
      val excluded = mutable.ListBuffer.empty[Exclusion]
      val required = mutable.Set.empty[String]
      for (thm <- t.thms) {
        val direct = audited(t.name).theorems(thm.name).oracles
        val unknown = unsupported(t.name)
        val needed = if (unknown.nonEmpty || direct.nonEmpty) Set.empty[String]
          else closure(prop_refs(thm.the_content.prop), scope)
        val unsafe = needed.filter(id => nodes(id).witness.exists(_.oracles.nonEmpty)).toList.sorted
        val oracles = (direct ::: unsafe.flatMap(id => nodes(id).witness.get.oracles)).distinct.sorted
        if (unknown.nonEmpty || oracles.nonEmpty)
          excluded += Exclusion(source(t.name, thm.name, thm.pos), oracles, unknown, unsafe)
        else { accepted += thm; required ++= needed }
      }
      if (accepted.nonEmpty) required ++= closure(nodes.values.filter(n =>
        n.kind == "foundation" && scope(n.source.theory)).map(_.id).toSet, scope)
      Theory(t.name, ordered.filter(required).map(nodes), accepted.toList, excluded.toList,
        unsupported(t.name), (System.nanoTime() - begin) / 1e9)
    }
    Result(release, native.name, sessions, nodes.toMap, reports, (System.nanoTime() - started) / 1e9)
  }
}
