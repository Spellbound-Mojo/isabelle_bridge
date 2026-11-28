package isabelle.isabelle_bridge

import isabelle._

/** Native inventory for the independent I3.4 kernel statement comparison. */
object Fields_Proof_Test {
  def main(args: Array[String]): Unit = Command_Line.tool {
    val options = Options.init() + "threads=2"
    val dirs = List(Bridge_Tool.home + Path.explode("tests/fixtures"))
    val background = Sessions.background(options, "Bridge_Proof_Fields", dirs = dirs).check_errors
    using(Export.open_session_context(Store(options), background)) { context =>
      if (args.headOption.contains("inspect")) {
        var dummy_terms = 0
        var dummy_types = 0
        val examples = scala.collection.mutable.ListBuffer.empty[String]
        def typ(t: Term.Typ): Unit = t match {
          case Term.Type("dummy", _) => dummy_types += 1
          case Term.Type(_, ts) => ts.foreach(typ)
          case _ => ()
        }
        def term(t: Term.Term): Unit = t match {
          case Term.Const("Pure.dummy_pattern", ts) =>
            dummy_terms += 1; ts.foreach(typ)
            if (examples.size < 4) examples += t.toString
          case Term.Const(_, ts) => ts.foreach(typ)
          case Term.Free(_, ty) => typ(ty)
          case Term.Var(_, ty) => typ(ty)
          case Term.Abs(_, ty, b) => typ(ty); term(b)
          case Term.App(f, x) => term(f); term(x)
          case Term.OFCLASS(ty, _) => typ(ty)
          case _ => ()
        }
        new Proof_Reader.Reader(context).read("HOL.Fields", selected = Some(Set(
          "Fields.classrel_division_ring_ring_1_no_zero_divisors"))) { root =>
          var pending = root.statement.proof :: root.boxes.map(_._2.proof)
          while (pending.nonEmpty) {
            val p = pending.head; pending = pending.tail
            p match {
              case Term.Abst(_, ty, q) => typ(ty); pending ::= q
              case Term.AbsP(_, h, q) => term(h); pending ::= q
              case Term.Appt(q, x) => term(x); pending ::= q
              case Term.AppP(q, r) => pending = q :: r :: pending
              case Term.PAxm(_, ts) => ts.foreach(typ)
              case Term.PThm(_, _, _, ts) => ts.foreach(typ)
              case Term.PClass(ty, _) => typ(ty)
              case Term.Hyp(h) => term(h)
              case _ => ()
            }
          }
        }
        File.write(Bridge_Tool.home + Path.explode("build/fields-proofs/erased-parameters.json"),
          JSON.Format(JSON.Object("typed_dummy_terms" -> dummy_terms,
            "dummy_type_occurrences" -> dummy_types, "examples" -> examples.toList)) + "\n")
      }
      else if (args.nonEmpty) {
        val count = args.head.toInt
        assert(count > 0 && count <= 516)
        val complete = Export_Theory.read_session(context, session_stack = true)
        val scope = complete.theory_graph.all_preds(List("HOL.Fields")).toSet
        val native = complete.copy(theory_graph = complete.theory_graph.restrict(scope))
        val audit = Bridge_Tool.audit_session(options, background, complete, new Console_Progress)
        val full = Definition_Plan.build(native, audit, Export_Reader.owners(native, context))
        val plan = full.copy(theories = full.theories.map(t =>
          if (t.name == "HOL.Fields") t.copy(accepted = t.accepted.take(count)) else t))
        Proof_Articles.write(native, plan, audit, Set("HOL.Fields"),
          Bridge_Tool.home + Path.explode("build/fields-proofs/probes/" + count), context,
          Translate.Signature.from_theories(complete.theories), progress = new Console_Progress)
      }
      val thms = Export_Theory.read_thms(context.theory("HOL.Fields", Some(Term.Cache.none)))
      assert(thms.size == 516 && thms.map(_.name).distinct.size == 516)
      assert(context.sessions_structure.theory_qualifier("HOL.Fields") == "HOL")
      val rows = thms.map(e => JSON.Object("name" -> e.name, "native" -> Native_Syntax.prop(e.the_content.prop)))
      val output = Bridge_Tool.home + Path.explode("build/fields-proofs/native-statements.json")
      Isabelle_System.make_directory(output.dir)
      File.write(output, JSON.Format(JSON.Object("release" -> "Isabelle2025-2",
        "owner" -> "HOL", "theory" -> "HOL.Fields", "cases" -> rows)) + "\n")
    }
    println("Native Fields inventory: 516 exact theorem statements")
  }
}
