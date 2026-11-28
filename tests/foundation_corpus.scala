package isabelle.isabelle_bridge

import isabelle._

/** Export the 22 pinned Isabelle/HOL foundation schemes as standalone articles. */
object Foundation_Corpus {
  def main(args: Array[String]): Unit = Command_Line.tool {
    val background = Sessions.background(Options.init(), "HOL").check_errors
    val (native, owners) = using(Export.open_session_context(Store(Options.init()), background)) { context =>
      val native = Export_Theory.read_session(context, session_stack = true)
      (native, Export_Reader.owners(native, context))
    }
    val audit = Derivation_Audit.read(Bridge_Tool.home + Path.explode("build/audit-HOL.yxml"))
    val plan = Definition_Plan.build(native, audit, owners)
    val translator = new Translate.Translator(Translate.Signature.from_theories(native.theories))
    val foundations = plan.nodes.values.filter(_.kind == "foundation").toList.sortBy(_.id)
    if (foundations.size != 22) error("Expected the 22 pinned foundation schemes")
    val directory = Bridge_Tool.home + Path.explode("build/foundations")
    Isabelle_System.make_directory(directory)
    val combined = new Article_Writer.Writer
    val report = foundations.map { n =>
      val translated = translator.proposition(n.axiom.get)
      val writer = new Article_Writer.Writer
      writer.statement(Statement_Syntax.Statement(n.source, translated, Nil, Nil))
      combined.statement(Statement_Syntax.Statement(n.source, translated, Nil, Nil))
      File.write(directory + Path.basic(n.source.theorem + ".art"), writer.result)
      JSON.Object("name" -> n.source.theorem, "theory" -> n.source.theory,
        "native" -> n.axiom.get.toString, "translated" -> translated.toString)
    }
    File.write(directory + Path.basic("schemes.json"), JSON.Format(report) + "\n")
    File.write(directory + Path.basic("isabelle_foundations.art"), combined.result)
    Output.writeln("Exported 22 native foundation schemes and articles")
  }
}
