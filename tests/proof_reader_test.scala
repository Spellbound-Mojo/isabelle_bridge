package isabelle.isabelle_bridge

import isabelle._

/** Expectations are the fixture's native propositions and Isabelle's own decoder. */
object Proof_Reader_Test {
  def main(args: Array[String]): Unit = Command_Line.tool {
    val options = Options.init() + "threads=2"
    val dirs = List(Bridge_Tool.home + Path.explode("tests/fixtures"))
    val List(session, theory, report) = args.toList: @unchecked
    val background = Sessions.background(options, session, dirs = dirs).check_errors
    try { using(Export.open_session_context(Store(options), background)) { context =>
      val reader = new Proof_Reader.Reader(context)
      if (session == "HOL" || theory.endsWith(".Proof_Unrecorded_Ancestor") ||
          theory.endsWith(".Proof_Oracle")) {
        val attempt = Exn.capture(reader.read(theory)(_ => ()))
        assert(attempt match {
          case Exn.Exn(exn) => Exn.message(exn).contains(
            if (session == "HOL") "record_proofs=2"
            else if (theory.endsWith(".Proof_Oracle")) "Cannot decode recorded proof"
            else "Missing proof")
          case _ => false
        }, "unrecorded proofs must be refused, including unnamed ancestor bodies")
      }
      else {
        var results = List.empty[Proof_Reader.Theorem]
        val measurement = reader.read(theory) { theorem =>
          if (session == "Bridge_Proof_Test") results ::= theorem
          if (session == "Bridge_Proof_Fields") {
            assert(theorem.source.owner == "HOL" && theorem.source.export_session == session,
              "recording in a separate session preserves the native owning session")
          }
          // Check the small fixture against the single-body API too. Native
          // Fields is streamed; re-decoding its large boxes for every root
          // would primarily benchmark duplicate work in this test.
          for ((id, proof) <- theorem.boxes if session == "Bridge_Proof_Test")
            assert(Export_Theory.read_proof(context, id, Some(Term.Cache.none)).contains(proof))
        }
        assert(measurement.theorems > 0 && measurement.boxes > 0)
        if (session == "Bridge_Proof_Fields")
          assert(measurement.theorems == 516, "all HOL.Fields theorem roots")
        if (session == "Bridge_Proof_Test") {
          val by_name = results.map(t => t.source.name -> t).toMap
          def get(name: String) = by_name("Proof_Fixture." + name)
          assert(results.size == 7)
          val implication = get("implication")
          val a = Term.App(Term.Const("HOL.Trueprop"),
            Term.Free(implication.statement.prop.args.head._1, Term.Type("HOL.bool")))
          assert(implication.statement.prop.term == Term.App(Term.App(Term.Const("Pure.imp"), a), a))
          assert(implication.source.owner == session && implication.source.position.nonEmpty)
          assert(get("named_reference").citations.exists(_.name == "Proof_Fixture.implication"))
          assert(get("hol_reference").citations.exists(t => t.owner == "HOL" && t.name == "HOL.TrueI"))
          assert(results.forall(_.oracles.isEmpty))
          val oracle = reader.expand(implication.source, implication.statement.copy(
            proof = Term.Oracle("test.oracle", a, Nil)), Proof_Reader.Limits())
          assert(oracle.oracles == List("test.oracle"))
          assert(measurement.constructors.keySet.contains("PBound"))
          assert(measurement.constructors.keySet.contains("Abst"), "native term abstraction")
          assert(measurement.constructors.keySet.contains("AbsP"))
          assert(measurement.constructors.keySet.contains("Appt"))
          assert(measurement.constructors.keySet.contains("PThm"))
          val tiny = Exn.capture(reader.read(theory, Proof_Reader.Limits(max_boxes = 1))(_ => ()))
          assert(tiny match {
            case Exn.Exn(exn) => Exn.message(exn).contains("box limit")
            case _ => false
          })
          val node_limit = Exn.capture(reader.expand(implication.source,
            implication.statement.copy(proof = Term.AppP(Term.Hyp(a), Term.Hyp(a))),
            Proof_Reader.Limits(max_nodes = 1)))
          assert(node_limit match {
            case Exn.Exn(exn) => Exn.message(exn).contains("node limit")
            case _ => false
          })
          // A nonexistent identity must not be silently treated as a citation.
          val missing = Exn.capture(reader.expand(implication.source,
            implication.statement.copy(proof = Term.PThm(Long.MaxValue, theory, Thm_Name.empty, Nil)),
            Proof_Reader.Limits()))
          assert(missing match {
            case Exn.Exn(exn) => Exn.message(exn).contains("Missing proof")
            case _ => false
          })
          var again = List.empty[Proof_Reader.Theorem]
          reader.read(theory)(t => again ::= t)
          assert(results == again, "re-reading a database preserves native identities and bodies")
          val inspected = scala.collection.mutable.Set.empty[Export_Theory.Thm_Id]
          val shared = scala.collection.mutable.Map.empty[Export_Theory.Thm_Id, Export_Theory.Proof]
          val citations = scala.collection.mutable.Set.empty[Proof_Reader.Source]
          reader.read(theory, already_inspected = inspected) { t =>
            for ((id, body) <- t.boxes) {
              assert(!shared.contains(id), "dependency preflight inspects a box once")
              shared(id) = body; inspected += id
            }
            citations ++= t.citations
          }
          assert(shared.toMap == results.flatMap(_.boxes).toMap, "all native box bodies retained in the union")
          assert(citations.toSet == results.flatMap(_.citations).toSet, "all citation boundaries retained")
        }
        File.write(Path.explode(report), JSON.Format(measurement.json) + "\n")
        println(JSON.Format(measurement.json))
      }
    } } catch { case ex: Throwable => ex.printStackTrace(); throw ex }
    println("Proof reader: passed " + theory)
  }
}
