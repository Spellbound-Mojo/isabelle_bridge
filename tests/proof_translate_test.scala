package isabelle.isabelle_bridge

import isabelle._

/** Native constructor coverage and refusals at the audited translation boundary. */
object Proof_Translate_Test {
  def main(args: Array[String]): Unit = Command_Line.tool {
    val options = Options.init() + "threads=2"
    val dirs = List(Bridge_Tool.home + Path.explode("tests/fixtures"))
    var constructors = Set.empty[String]
    var refused = 0
    val output = Bridge_Tool.home + Path.explode("build/proof-commands")
    Isabelle_System.make_directory(output)
    for ((session, theory, expected_count) <- List(
      ("Bridge_Proof_Test", "Bridge_Proof_Test.Proof_Fixture", 7),
      ("Bridge_Proof_Constructors", "Bridge_Proof_Constructors.Proof_Constructors", 40))) {
      val background = Sessions.background(options, session, dirs = dirs).check_errors
      using(Export.open_session_context(Store(options), background)) { context =>
        val complete = Export_Theory.read_session(context, session_stack = true)
        val included = complete.theory_graph.all_preds(List(theory)).toSet
        val native = complete.copy(theory_graph = complete.theory_graph.restrict(included))
        val audit = Bridge_Tool.audit_session(options, background, complete, new Progress)
        val owners = Export_Reader.owners(native, context)
        assert(owners("HOL.HOL") == "HOL", "recording must preserve native ownership")
        val plan = Definition_Plan.build(native, audit, owners)
        var roots = List.empty[Proof_Reader.Theorem]
        val reader = new Proof_Reader.Reader(context)
        val measurement = reader.read(theory)(t => roots ::= t)
        assert(roots.size == expected_count, "native root inventory for " + theory)
        constructors ++= measurement.constructors.keySet
        File.write(output + Path.basic(session + "-constructors.json"), JSON.Format(measurement.json) + "\n")
        if (session == "Bridge_Proof_Test") {
          val original = roots.find(_.source.name == "Proof_Fixture.implication").get
          val h = original.statement.prop.term match {
            case Term.App(Term.App(Term.Const("Pure.imp", Nil), p), q) if p == q => p
            case _ => error("Unexpected native implication fixture")
          }
          def root(p: Term.Proof): Proof_Reader.Theorem = original.copy(
            statement = original.statement.copy(proof = p), boxes = Nil, citations = Nil)
          def translate(t: Proof_Reader.Theorem, p: Definition_Plan.Result = plan): String = {
            val writer = new Article_Writer.Writer(3, Native_Names(p))
            new Proof_Translate.Translator(native, p, audit, writer).write(t)
            writer.result
          }
          def reject(fragment: String)(body: => Unit): Unit = {
            assert(Exn.capture(body) match {
              case Exn.Exn(ex) => Exn.message(ex).contains(fragment)
              case _ => false
            }, "Expected refusal: " + fragment)
            refused += 1
          }
          // Isabelle's closed exports use PBound. Exercise the separate Hyp
          // constructor with the exact same audited native statement, then
          // have the companion reader check its independent meaning.
          val hypothesis = root(Term.AbsP("h", h, Term.Hyp(h)))
          val article = translate(hypothesis)
          assert(article == translate(hypothesis), "deterministic proof output")
          File.write(output + Path.basic("hyp.art"), article)
          val erased_type = Term.Type("dummy")
          val bool = Term.Type("HOL.bool")
          for ((label, ty) <- List("hidden-type" -> erased_type,
              "typed-term" -> bool, "function-term" -> Term.Type("fun", List(bool, bool)))) {
            val erased = root(Term.Appt(Term.Abst("hidden", ty, hypothesis.statement.proof),
              Term.Const("Pure.dummy_pattern", List(ty))))
            File.write(output + Path.basic(label + ".art"), translate(erased))
          }
          reject("Malformed erased proof term") {
            translate(root(Term.Appt(Term.Abst("hidden", bool, hypothesis.statement.proof),
              Term.Const("Pure.dummy_pattern")))); ()
          }
          reject("Malformed erased proof type") {
            translate(root(Term.Abst("hidden", Term.Type("dummy", List(bool)), hypothesis.statement.proof))); ()
          }
          constructors += "Hyp"
          reject("audited statement") { translate(hypothesis.copy(source = original.source.copy(name = "forged"))); () }
          reject("audited statement") { translate(hypothesis.copy(source = original.source.copy(owner = "forged"))); () }
          reject("audited statement") { translate(hypothesis.copy(statement = hypothesis.statement.copy(
            prop = hypothesis.statement.prop.copy(term = h)))); () }
          reject("Oracle") { translate(root(Term.Oracle("test.oracle", h, Nil))); () }
          reject("Oracle") { translate(hypothesis.copy(oracles = List("test.oracle"))); () }
          reject("Missing native proof") { translate(root(Term.MinProof)); () }
          reject("Loose proof hypothesis") { translate(root(Term.PBound(0))); () }
          reject("Loose proof hypothesis") { translate(root(Term.PBound(-1))); () }
          reject("native proposition") { translate(root(Term.Hyp(h))); () }
          reject("hypothesis") { translate(root(Term.Hyp(original.statement.prop.term))); () }
          reject("Unknown native axiom") { translate(root(Term.PAxm("forged", Nil))); () }
          reject("type argument arity") { translate(root(Term.PAxm("Pure.reflexive", Nil))); () }
          reject("unaudited proof citation") { translate(root(Term.PThm(Long.MaxValue, theory, Thm_Name.empty, Nil))); () }
          val referenced = roots.find(_.source.name == "Proof_Fixture.named_reference").get
          val excluded = plan.copy(theories = plan.theories.map(t => t.copy(
            accepted = t.accepted.filterNot(_.name == original.source.name))))
          reject("unaudited proof citation") { translate(referenced, excluded); () }
          reject("unaudited proof root") { translate(original, excluded); () }
          val (id, box) = original.boxes.head
          // Native box DAG depth is independent of syntax nesting. Preserve
          // parameter scopes along a chain beyond the 512-node syntax limit.
          val prop = original.statement.prop
          def link(serial: Long): Term.Proof = prop.args.foldLeft[Term.Proof](
            Term.PThm(serial, theory, Thm_Name.empty,
              prop.typargs.map { case (n, s) => Term.TFree(n, s) })) {
            case (p, (n, t)) => Term.Appt(p, Term.Free(n, t))
          }
          val chain = (0 until 600).map { i =>
            val proof = if (i == 599) hypothesis.statement.proof else link(900000001L + i)
            Export_Theory.Thm_Id(900000000L + i, theory) ->
              Export_Theory.Proof(prop.typargs, prop.args, prop.term, proof)
          }.toList
          File.write(output + Path.basic("box-chain.art"), translate(root(link(900000000L)).copy(boxes = chain)))
          val chained = root(link(900000000L)).copy(boxes = chain)
          def repeated(second: Proof_Reader.Theorem): String = {
            val writer = new Article_Writer.Writer(3, Native_Names(plan))
            val translator = new Proof_Translate.Translator(native, plan, audit, writer)
            translator.write(chained)
            translator.write(second)
            writer.result
          }
          val shared_boxes = repeated(chained)
          assert(shared_boxes == repeated(chained), "deterministic retained boxes")
          File.write(output + Path.basic("box-sharing.art"), shared_boxes)
          reject("Native proof box changed") {
            repeated(chained.copy(boxes = chain.init :+ (chain.last._1 ->
              chain.last._2.copy(proof = Term.MinProof)))); ()
          }
          reject("Missing retained native proof child") {
            repeated(chained.copy(boxes = chain.init)); ()
          }
          val escaping = root(Term.PThm(id.serial, id.theory_name, Thm_Name.empty, Nil)).copy(
            boxes = List(id -> box.copy(term = Term.App(Term.Const("HOL.Trueprop"),
              Term.Const("Pure.dummy_pattern", List(bool))))))
          reject("Unresolved dummy pattern") { translate(escaping); () }
          val cycle = root(Term.PThm(id.serial, id.theory_name, Thm_Name.empty, Nil)).copy(
            boxes = List(id -> box.copy(proof = Term.PThm(id.serial, id.theory_name, Thm_Name.empty, Nil))))
          reject("Cyclic native proof box") { translate(cycle); () }
          reject("Duplicate native proof box") { translate(cycle.copy(boxes = cycle.boxes ::: cycle.boxes)); () }
          val deep = (0 until 514).foldLeft[Term.Proof](Term.PBound(0))((p, _) => Term.AbsP("h", h, p))
          reject("resource limit") { translate(root(deep)); () }
          reject("resource limit") { new Proof_Commands.Logic(new Article_Writer.Writer(3), max_nodes = 1); () }
        }
        else {
          val original = roots.find(_.source.name == "Proof_Constructors.arity_bridge_marker_bool").get
          val proof = original.statement.prop.term match {
            case Term.OFCLASS(ty, cls) => Term.PClass(ty, cls)
            case other => error("Unexpected native class-membership statement: " + other)
          }
          val membership = original.copy(statement = original.statement.copy(proof = proof),
            boxes = Nil, citations = Nil)
          val single = plan.copy(theories = plan.theories.map(t =>
            if (t.name == theory) t.copy(accepted = t.accepted.filter(_.name == original.source.name)) else t))
          Statement_Articles.write(native, single, audit, Set(theory), output + Path.basic("pclass"),
            Some(Statement_Articles.Proofs(Map(theory -> Definition_Plan.prop_refs(original.statement.prop)),
              (_, writer) => {
                new Proof_Translate.Translator(native, single, audit, writer).write(membership)
                Nil
              })), signature = Some(Translate.Signature.from_theories(complete.theories)))
          constructors += "PClass"
        }
      }
    }
    assert(constructors == Set("Abst", "AbsP", "Appt", "AppP", "PBound", "Hyp", "PClass", "PAxm", "PThm"),
      "native constructor coverage: " + constructors.toList.sorted.mkString(", "))
    File.write(output + Path.basic("translation-tests.json"), JSON.Format(JSON.Object(
      "constructors" -> constructors.toList.sorted, "refusals" -> refused, "deterministic" -> true)) + "\n")
    println("Native proof translation: all nine constructors and " + refused + " refusals passed")
  }
}
