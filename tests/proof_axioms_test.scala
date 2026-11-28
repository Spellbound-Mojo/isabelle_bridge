package isabelle.isabelle_bridge

import isabelle._

/** Native defining equations are independent expected values for the logical
  * PAxm case, including HOL's distinct conjunction, Ex1 and If encodings. */
object Proof_Axioms_Test {
  def main(args: Array[String]): Unit = Command_Line.tool {
    val options = Options.init() + "threads=2"
    val background = Sessions.background(options, "HOL").check_errors
    using(Export.open_session_context(Store(options), background)) { context =>
      val complete = Export_Theory.read_session(context, session_stack = true)
      val included = complete.theory_graph.all_preds(List("HOL.HOL")).toSet
      val native = complete.copy(theory_graph = complete.theory_graph.restrict(included))
      val audit = Bridge_Tool.audit_session(options, background, complete, new Progress)
      val owners = Export_Reader.owners(complete, context).filter { case (name, _) => included(name) }
      val plan = Definition_Plan.build(native, audit, owners)
      val writer = new Article_Writer.Writer(3, Native_Names(plan))
      val syntax = new Translate.Translator(Translate.Signature.from_theories(native.theories))
      val logic = new Proof_Commands.Logic(writer, max_nodes = 10000000)
      val selected = plan.nodes.values.filter(n => n.kind == "logical_definition" && n.source.theory == "HOL.HOL")
        .toList.sortBy(_.source.theorem)
      assert(selected.size == 9, "the nine native HOL logical definitions")
      for (node <- selected) {
        logic.begin_root()
        val name = node.equation.get.definition.axiom_name
        val equation = node.equation.get
        try logic.publish(logic.native_definition(
          syntax.expression(equation.head).asInstanceOf[Statement_Syntax.Constant], syntax.definition(equation)))
        catch { case ex: Throwable => error(name + ": " + Exn.message(ex)) }
        println("Logical definition: " + name)
        writer.finish_proof()
      }
      File.write(Bridge_Tool.home + Path.explode("build/proof-commands/logical-definitions.art"), writer.result)
      println("Native logical definitions: " + selected.size)
    }
  }
}
