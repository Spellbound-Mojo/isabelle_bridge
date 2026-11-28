package isabelle.isabelle_bridge

import isabelle._

/** Reproduce the I3.2 writer as a comparison; this is not a public CLI mode.
  * Its existing type/per-root-term/native-box sharing remains enabled. */
object Proof_Sharing_Export_Test {
  def main(args: Array[String]): Unit = Command_Line.tool {
    val options = Options.init() + "threads=2"
    val dirs = List(Bridge_Tool.home + Path.explode("tests/fixtures"))
    for ((session, theory) <- List(
      "Bridge_Proof_Test" -> "Bridge_Proof_Test.Proof_Fixture",
      "Bridge_Proof_Constructors" -> "Bridge_Proof_Constructors.Proof_Constructors")) {
      val background = Sessions.background(options, session, dirs = dirs).check_errors
      using(Export.open_session_context(Store(options), background)) { context =>
        val complete = Export_Theory.read_session(context, session_stack = true)
        val scope = complete.theory_graph.all_preds(List(theory)).toSet
        val native = complete.copy(theory_graph = complete.theory_graph.restrict(scope))
        val audit = Bridge_Tool.audit_session(options, background, complete, new Progress)
        val plan = Definition_Plan.build(native, audit, Export_Reader.owners(native, context))
        Proof_Articles.write(native, plan, audit, Set(theory),
          Bridge_Tool.home + Path.explode("build/proof-sharing/baseline-articles"), context,
          Translate.Signature.from_theories(complete.theories), share = false)
      }
    }
    println("I3.2 native baseline articles regenerated")
  }
}
