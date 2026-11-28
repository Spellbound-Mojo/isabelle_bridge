package isabelle.isabelle_bridge

import isabelle._

/** Native evidence for function-type class membership required by HOL articles. */
object Function_Instance_Audit {
  def main(args: Array[String]): Unit = Command_Line.tool {
    val background = Sessions.background(Options.init(), "HOL").check_errors
    val native = using(Export.open_session_context(Store(Options.init()), background)) {
      context => Export_Theory.read_session(context, session_stack = true)
    }
    val rows = native.theories.flatMap(t => t.arities.filter(a =>
      a.type_name == "fun" && a.codomain != "HOL.type").map(a => (t.name, a)))
    if (rows.isEmpty) error("Pinned HOL no longer requires function class instances")
    val audit = Derivation_Audit.read(Bridge_Tool.home + Path.explode("build/audit-HOL.yxml"))
    for ((name, arity) <- rows) {
      val key = Derivation_Audit.Sort_Key("arity", arity.type_name, arity.domain, arity.codomain)
      if (audit.theories(name).sorts(key).oracles.nonEmpty)
        error("Function arity uses an oracle: " + key)
    }
    val report = JSON.Object("release" -> "Isabelle2025-2", "session" -> "HOL",
      "function_arity_rows" -> rows.size,
      "arities" -> rows.map { case (at, a) =>
        JSON.Object("introduced_in" -> at, "domain_sorts" -> a.domain, "class" -> a.codomain)
      })
    File.write(Bridge_Tool.home + Path.explode("build/function-instances-HOL.json"),
      JSON.Format(report) + "\n")
    Output.writeln("Function-instance audit: " + rows.size + " non-universal HOL arities")
  }
}
