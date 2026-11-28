package isabelle.isabelle_bridge

import isabelle._

/** Native definitions and theorems exported as extended OpenTheory statement articles. */
object Statement_Articles_Test {
  def main(args: Array[String]): Unit = Command_Line.tool {
    val options = Options.init() + "threads=2"
    val session = if (args.nonEmpty) args(0) else "HOL"
    val background = Sessions.background(options, session,
      dirs = List(Bridge_Tool.home + Path.explode("tests/fixtures"))).check_errors
    val (native, owners) = using(Export.open_session_context(Store(options), background)) { context =>
      val native = Export_Theory.read_session(context, session_stack = true)
      (native, Export_Reader.owners(native, context))
    }
    val audit = Derivation_Audit.read(Bridge_Tool.home + Path.explode("build/audit-" + session + ".yxml"))
    val plan = Definition_Plan.build(native, audit, owners)
    if (owners("Pure") != "Pure" || owners("Main") != "HOL")
      error("Native export ownership must include global theory names")
    val names = Native_Names(plan)
    val descendant = Native_Names(plan.copy(session = "AnselmGod"))
    for (n <- plan.nodes.values; d <- n.type_definition) {
      for (part <- List(d.abs_name, d.rep_name)) {
        val expected = Native_Names(plan.release, Map(("constant", part) -> owners(n.source.theory)))
          .constant(part)
        if (names.constant(part) != expected || descendant.constant(part) != expected)
          error("Typedef parts must retain their native owning session: " + part)
      }
    }
    val selected = if (args.length > 1) args.drop(1).toList else List("HOL.Orderings")
    val output = Bridge_Tool.home + Path.explode("build/native-articles")
    val results = Statement_Articles.write(native, plan, audit, selected.toSet, output)
    if (results.map(_.theory).toSet != selected.toSet || results.exists(_.theorems == 0))
      error("Native article selection was not exported")
    for (r <- results) {
      val text = File.read(output + Path.basic(session) + Path.basic(r.theory + ".art"))
      if (text.linesIterator.count(_ == "thm") < r.theorems ||
          !text.startsWith("6\nversion\n\"opentheory.extended.2\"\npragma\n"))
        error("Malformed native statement article")
      if (!text.contains("\"HOL.type\"\n") || !text.contains(".HOL.type\"\n"))
        error("Native articles must declare universal arities before stronger instances")
    }
    Output.writeln("Native statement articles: " + results.map(r => r.theory + "=" + r.theorems).mkString(", "))
  }
}
