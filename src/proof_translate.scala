package isabelle.isabelle_bridge

import isabelle._
import scala.collection.mutable
import scala.util.control.TailCalls.{TailRec, done, tailcall}

/** R-4: native proof boxes and citation boundaries. Every produced sequent is
  * checked against its native proposition before it can be exported.
  */
private[isabelle_bridge] object Proof_Translate {
  import Statement_Syntax._

  class Translator(native: Export_Theory.Session, plan: Definition_Plan.Result,
    audit: Derivation_Audit.Result, writer: Article_Writer.Writer) {
    private val syntax = new Translate.Translator(Translate.Signature.from_theories(native.theories), max_nodes = 10000000)
    private val logic = new Proof_Commands.Logic(writer, max_nodes = 100000000)
    private val theorems = native.theories.flatMap(t => t.thms.map(e =>
      Export_Theory.Thm_Id(e.serial, t.name) -> (t.name, e))).toMap
    private val accepted = plan.theories.flatMap(t => t.accepted.map(e =>
      Export_Theory.Thm_Id(e.serial, t.name))).toSet
    private val axioms = native.theories.flatMap(t => t.axioms.map(e => e.name -> (t.name, e))).toMap
    private val definitions = plan.nodes.values.flatMap(n => n.equation.map(e =>
      e.definition.axiom_name -> n) ++ n.type_definition.map(d => d.axiom_name -> n)).toMap
    native.theories.foreach(audit.validate)
    private val citations = mutable.LinkedHashMap.empty[Export_Theory.Thm_Id, Source]
    private case class Retained_Box(body: Export_Theory.Proof, proof: logic.Proof,
      children: Set[Export_Theory.Thm_Id])
    private val retained_boxes = mutable.Map.empty[Export_Theory.Thm_Id, Retained_Box]
    private var retained_nodes = 0
    private var retained_theory = ""
    private val published = mutable.Set.empty[Export_Theory.Thm_Id]
    def sources: List[Source] = citations.values.toList
    private var remaining = 1000000
    private def spend(depth: Int): Unit = {
      remaining -= 1
      if (remaining < 0) error("Native proof translation resource limit: work quota 1000000")
      if (depth > 512) error("Native proof translation resource limit: depth " + depth)
    }
    private def source(theory: String, name: String, position: Position.T): Source =
      Source("Isabelle", plan.release, plan.sessions(theory), theory, name, position)
    private def close(p: logic.Proof, variables: List[Free]): logic.Proof =
      variables.reverse.foldLeft(p)((q, v) => logic.forall_intro(v, q))
    private def header(prop: Export_Theory.Prop, scope: syntax.Proof_Scope): List[Free] =
      prop.args.map { case (n, t) => scope.parameter(n, t) }
    private def instantiate(p: logic.Proof, prop: Export_Theory.Prop,
      arguments: List[Term.Typ]): logic.Proof = {
      if (prop.typargs.size != arguments.size) error("Proof type argument arity")
      val substitution = prop.typargs.zip(arguments).map { case ((n, s), t) =>
        (syntax.typ(Term.TFree(n, s)).asInstanceOf[Type_Variable], syntax.typ(t))
      }.filter { case (a, b) => a != b }
      if (substitution.isEmpty) p else logic.inst_types(p, substitution)
    }

    // Native PAxm/PThm term parameters follow the export header. R-2 closes
    // statements in first-occurrence order; checked elimination/introduction
    // makes that reordering explicit, including unused native parameters.
    private def scheme(prop: Export_Theory.Prop, src: Source): logic.Proof = {
      val scope = new syntax.Proof_Scope(prop, logic.fresh)
      val expected = scope.expression(prop.term)
      val first = scope.variables
      val formula = syntax.proposition(prop)
      val cited = logic.citation(src, formula.term)
      val opened = first.foldLeft(cited)((p, v) => logic.forall_elim(p, v))
      close(logic.fit(opened, expected), header(prop, scope))
    }

    private def citation(id: Export_Theory.Thm_Id): (Export_Theory.Prop, logic.Proof) = {
      if (!accepted(id)) error("Excluded or unaudited proof citation: " + id)
      val (theory, entity) = theorems.getOrElse(id, error("Missing named citation: " + id))
      val src = source(theory, entity.name, entity.pos)
      citations(id) = src
      val prop = entity.the_content.prop
      (prop, scheme(prop, src))
    }

    private def unfold(constant: Constant): logic.Proof = constant.symbol match {
      case Imported(name) =>
        val equation = plan.nodes("constant:" + name).equation.get
        val generic = syntax.expression(equation.head).asInstanceOf[Constant]
        val proof = logic.definition(Imported(name), generic, syntax.definition(equation))
        val substitutions = generic.arguments.zip(constant.arguments).map {
          case (v: Type_Variable, t) => (v, t)
          case _ => error("Nongeneric definition scheme: " + name)
        }.filter { case (a, b) => a != b }
        if (substitutions.isEmpty) proof else logic.inst_types(proof, substitutions)
      case _ => error("Expected a native defined constant")
    }

    private def axiom(name: String): (Export_Theory.Prop, logic.Proof) = {
      val (theory, entity) = axioms.getOrElse(name, error("Unknown native axiom: " + name))
      val prop = entity.the_content.prop
      plan.nodes.get("axiom:" + name) match {
        case Some(n) if n.kind == "foundation" || n.kind == "universal_type_arity" =>
          (prop, scheme(prop, n.source))
        case _ =>
          val n = definitions.getOrElse(name, error("Unsupported native axiom: " + name))
          val scope = new syntax.Proof_Scope(prop, logic.fresh)
          val expected = scope.expression(prop.term)
          lazy val equation = n.equation.get
          val result = n.kind match {
            case "logical_definition" =>
              val constant = scope.expression(equation.head).asInstanceOf[Constant]
              val base = logic.native_definition(constant, syntax.definition(equation))
              equation.arguments.foldLeft(base)((p, t) =>
                logic.app_rule(p, logic.refl(scope.expression(t))))
            case "constant_definition" =>
              val constant = scope.expression(equation.head)
              val symbol = constant match {
                case Constant(s @ Imported(_), _, _) => s
                case _ => error("Unexpected definition constant: " + name)
              }
              val base = logic.definition(symbol, constant, syntax.definition(equation))
              equation.arguments.foldLeft(base)((p, t) =>
                logic.app_rule(p, logic.refl(scope.expression(t))))
            case "instance_definition" =>
              val constant = scope.expression(equation.head)
              val arguments = equation.head match {
                case Term.Const(_, ts) => ts.map(scope.typ)
                case _ => error("Malformed native instance definition: " + name)
              }
              val base = logic.instance_definition(equation.definition.name, arguments,
                constant, syntax.definition(equation))
              equation.arguments.foldLeft(base)((p, t) =>
                logic.app_rule(p, logic.refl(scope.expression(t))))
            case "class_definition" =>
              val (ty, cls) = equation.head match {
                case Term.OFCLASS(t, c) => (scope.typ(t), c)
                case _ => error("Malformed native class definition: " + name)
              }
              def conjunction(rhs: Term.Term): (Expr, logic.Proof) = rhs match {
                case Term.App(Term.App(Term.Const("Pure.conjunction", Nil), sup @ Term.OFCLASS(_, _)), rest) =>
                  val left = scope.expression(sup)
                  val (right, converted) = conjunction(rest)
                  val native_right = scope.expression(rest)
                  val congruence = logic.app_rule(logic.app_rule(logic.refl(core("and")), logic.refl(left)), converted)
                  val pure = plan.nodes("constant:Pure.conjunction").equation.get
                  val constant = syntax.expression(pure.head)
                  val definition = logic.definition(Imported("Pure.conjunction"), constant, syntax.definition(pure))
                  val applied = logic.app_rule(logic.app_rule(definition, logic.refl(left)), logic.refl(native_right))
                  val native_eq = logic.trans(logic.and_church(left, native_right), logic.sym(applied))
                  (logic.both(left, right), logic.trans(congruence, native_eq))
                case _ => val t = scope.expression(rhs); (t, logic.refl(t))
              }
              val (body, converted) = conjunction(equation.rhs)
              val base = logic.class_definition(cls, ty, body, n.class_declaration.get.params.nonEmpty)
              logic.trans(logic.app_rule(base, logic.refl(core("type", List(ty)))), converted)
            case "type_definition" =>
              val d = n.type_definition.get
              def premises(t: Expr): (List[Expr], Expr) = t match {
                case App(App(Constant(Core("imp"), _, _), p, _), q, Prop) =>
                  val (ps, body) = premises(q); (p :: ps, body)
                case _ => (Nil, t)
              }
              val (conditions, goal) = premises(expected)
              val (constant, rep, abs, set) = goal match {
                case App(App(App(c @ Constant(Imported("Typedef.type_definition"), _, _), r, _), a, _), s, Prop) =>
                  (c, r, a, s)
                case _ => error("Unexpected native typedef proposition: " + name)
              }
              val old_type = syntax.typ(d.rep_type)
              val new_type = syntax.typ(d.abs_type)
              val x = logic.fresh(new_type); val y = logic.fresh(old_type)
              val member = syntax.expression(Term.Const("Set.member", List(d.rep_type)))
              val predicate = logic.lam(y, logic.apply(logic.apply(member, y), set))
              val (ar, ra) = logic.type_definition(d.name, abs, rep, predicate)
              val inverse = logic.app_rule(ar, logic.refl(x))
              val membership = logic.eq_mp(logic.app_rule(ra, logic.refl(logic.apply(rep, x))),
                logic.app_rule(logic.refl(rep), inverse))
              val py = logic.apply(predicate, y)
              val reverse = logic.imp_intro(py,
                logic.eq_mp(logic.sym(logic.app_rule(ra, logic.refl(y))), logic.assume(py)))
              val expanded = logic.and_intro(logic.forall_intro(x, membership),
                logic.and_intro(logic.forall_intro(x, inverse), logic.forall_intro(y, reverse)))
              val definition = List(rep, abs, set).foldLeft(unfold(constant))((p, t) =>
                logic.app_rule(p, logic.refl(t)))
              conditions.reverse.foldLeft(logic.eq_mp(logic.sym(definition), expanded))((p, h) => logic.imp_intro(h, p))
            case _ => error("Native definition proof not implemented: " + n.kind + ":" + name)
          }
          (prop, close(logic.fit(result, expected), header(prop, scope)))
      }
    }

    def write(theorem: Proof_Reader.Theorem): Unit = {
      try write_checked(theorem)
      catch { case scala.util.control.NonFatal(ex) =>
        error("Proof " + theorem.source.theory + ":" + theorem.source.name + ": " + Exn.message(ex))
      }
    }

    private def write_checked(theorem: Proof_Reader.Theorem): Unit = {
      if (!accepted(theorem.source.id)) error("Excluded or unaudited proof root: " + theorem.source.name)
      val (owner, entity) = theorems(theorem.source.id)
      if (entity.the_content.prop != theorem.statement.prop || entity.name != theorem.source.name ||
          plan.sessions(owner) != theorem.source.owner)
        error("Native proof root disagrees with audited statement: " + theorem.source.name)
      if (theorem.oracles.nonEmpty) error("Oracle in native proof: " + theorem.source.name)
      for (c <- theorem.citations if !accepted(c.id)) error("Excluded or unaudited proof citation: " + c.name)
      remaining = 1000000
      logic.begin_root()
      val boxes = theorem.boxes.toMap
      if (boxes.size != theorem.boxes.size) error("Duplicate native proof box")
      if (retained_theory != theorem.source.theory) {
        retained_boxes.clear(); published.clear(); retained_nodes = 0; retained_theory = theorem.source.theory
      }
      for ((id, box) <- boxes; old <- retained_boxes.get(id)) {
        if (box != old.body) error("Native proof box changed within an export: " + id)
        if (!old.children.forall(boxes.contains)) error("Missing retained native proof child: " + id)
      }
      val cache = mutable.Map.empty[Export_Theory.Thm_Id, (Export_Theory.Prop, logic.Proof)]
      val active = mutable.Set.empty[Export_Theory.Thm_Id]
      var active_stack = List.empty[Export_Theory.Thm_Id]
      val children = mutable.Map.empty[Export_Theory.Thm_Id, Set[Export_Theory.Thm_Id]]
      val publication_sensitive = mutable.Set.empty[Export_Theory.Thm_Id]
      def unstable(): Unit = active.foreach { id => spend(0); publication_sensitive += id }
      def retain_box(id: Export_Theory.Thm_Id, proof: logic.Proof): Unit = {
        val deps = children.getOrElse(id, Set.empty)
        if (!publication_sensitive(id) && proof.hypotheses.isEmpty && deps.forall(retained_boxes.contains) &&
            retained_boxes.size < 10000 && retained_nodes < 1000000) {
          val box = boxes(id)
          var nodes = 0
          var pending = List(box.proof)
          while (pending.nonEmpty && nodes <= 1000000 - retained_nodes) {
            spend(0); nodes += 1
            val p = pending.head; pending = pending.tail
            p match {
              case Term.Abst(_, _, q) => pending ::= q
              case Term.AbsP(_, _, q) => pending ::= q
              case Term.Appt(q, _) => pending ::= q
              case Term.AppP(q, r) => pending = q :: r :: pending
              case _ => ()
            }
          }
          if (nodes <= 1000000 - retained_nodes) {
            writer.retain_proof(proof.key)
            retained_boxes(id) = Retained_Box(box, proof, deps)
            retained_nodes += nodes
          }
        }
      }
      // PAxm denotes a fixed foundation or an existing definition, not a named
      // theorem citation. Its closed generic proof is invariant within a root.
      val axiom_proofs = mutable.Map.empty[String, (Export_Theory.Prop, logic.Proof)]
      val instances = mutable.Map.empty[(Int, List[Term.Typ]), logic.Proof]
      def instance(proof: logic.Proof, prop: Export_Theory.Prop, types: List[Term.Typ]): logic.Proof =
        instances.getOrElseUpdate((proof.key, types), instantiate(proof, prop, types))
      def reference(id: Export_Theory.Thm_Id, types: List[Term.Typ], depth: Int): TailRec[logic.Proof] = tailcall {
        spend(depth)
        if (boxes.contains(id)) {
          active_stack.headOption.foreach { parent =>
            children(parent) = children.getOrElse(parent, Set.empty) + id
          }
          retained_boxes.get(id).foreach { old => cache(id) = (old.body.prop, old.proof) }
        }
        // Only this theory's named proofs are published during this pass.
        // Ancestor citations retain their original checked evidence and
        // Source through the reused derivation, even if a later root could
        // supply another proof of the same proposition.
        else if (theorems.get(id).exists(_._1 == theorem.source.theory) && !published(id)) unstable()
        cache.get(id) match {
          case Some((prop, proof)) => done(instance(proof, prop, types))
          case None =>
            if (!active.add(id)) error("Cyclic native proof box: " + id)
            active_stack ::= id
            val result = boxes.get(id) match {
              case Some(box) =>
                val prop = Export_Theory.Prop(box.typargs, box.args, box.term)
                val scope = new syntax.Proof_Scope(prop, logic.fresh)
                val expected = scope.expression(prop.term)
                // A referenced box has its own syntactic depth. TailCalls
                // keeps long acyclic box chains off the JVM call stack while
                // preserving the original traversal and citation order.
                compile(box.proof, scope, Nil, Nil, 0).map { proof =>
                  (prop, close(logic.fit(proof, expected), header(prop, scope)))
                }
              case None => done(citation(id))
            }
            result.map { case (prop, proof) =>
              active -= id
              active_stack = active_stack.tail
              if (boxes.contains(id)) retain_box(id, proof)
              if (publication_sensitive(id) || boxes.contains(id) && !retained_boxes.contains(id)) unstable()
              cache(id) = (prop, proof)
              instance(proof, prop, types)
            }
        }
      }
      def compile(p: Term.Proof, scope: syntax.Proof_Scope,
        bound: List[(Term.Typ, Free)], hypotheses: List[Expr], depth: Int): TailRec[logic.Proof] = tailcall {
        spend(depth)
        def term(t: Term.Term): Expr = scope.body_expression(t, bound)
        def recurse(q: Term.Proof): TailRec[logic.Proof] = compile(q, scope, bound, hypotheses, depth + 1)
        p match {
          case Term.Abst(_, ty, body) =>
            val variable = logic.fresh(scope.body_type(ty))
            compile(body, scope, (ty, variable) :: bound, hypotheses, depth + 1).map(logic.forall_intro(variable, _))
          case Term.AbsP(_, hyp, body) =>
            val h = term(hyp)
            compile(body, scope, bound, h :: hypotheses, depth + 1).map(logic.imp_intro(h, _))
          case Term.Appt(f, x) => recurse(f).map(logic.forall_elim(_, term(x)))
          case Term.AppP(f, x) =>
            recurse(f).flatMap { function =>
              val antecedent = function.conclusion match {
                case App(App(Constant(Core("imp"), _, _), a, _), _, Prop) => a
                case _ => error("Native proof application expects an implication")
              }
              recurse(x).map(argument => logic.imp_elim(function, logic.fit(argument, antecedent)))
            }
          case Term.PBound(i) =>
            if (i < 0 || i >= hypotheses.size) error("Loose proof hypothesis index")
            done(logic.assume(hypotheses(i)))
          case Term.Hyp(h) => done(logic.assume(term(h)))
          case Term.PClass(ty, cls) => done(logic.membership(scope.body_type(ty), cls))
          case Term.PAxm(name, types) =>
            val (prop, proof) = axiom_proofs.getOrElseUpdate(name, axiom(name))
            done(instance(proof, prop, types.map(scope.native_type)))
          case Term.PThm(serial, theory, _, types) =>
            reference(Export_Theory.Thm_Id(serial, theory), types.map(scope.native_type), depth + 1)
          case Term.MinProof => error("Missing native proof body")
          case Term.Oracle(name, _, _) => error("Oracle in native proof: " + name)
        }
      }
      val prop = theorem.statement.prop
      val scope = new syntax.Proof_Scope(prop, logic.fresh)
      val expected = scope.expression(prop.term)
      val generalized = scope.variables
      val proof = logic.fit(compile(theorem.statement.proof, scope, Nil, Nil, 0).result, expected)
      val closed = close(proof, generalized)
      val statement = syntax.proposition(prop).term
      logic.publish(logic.fit(closed, statement))
      writer.finish_proof()
      published += theorem.source.id
    }
  }
}
