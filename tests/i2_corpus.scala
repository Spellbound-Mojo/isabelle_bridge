package isabelle.isabelle_bridge

import isabelle._

/** Direct native evidence for I2.4; no bridge translation or declaration plan. */
object I2_Corpus {
  import Native_Syntax.prop

  def main(args: Array[String]): Unit = Command_Line.tool {
    val options = Options.init() + "threads=2"
    val background = Sessions.background(options, "HOL").check_errors
    val native = using(Export.open_session_context(Store(options), background)) {
      context => Export_Theory.read_session(context, session_stack = true)
    }
    val operators = Set("Groups.plus_class.plus", "Groups.times_class.times",
      "Fields.inverse_class.inverse", "Orderings.ord_class.less_eq")
    val selection = Library.trim_split_lines(File.read(Bridge_Tool.home +
      Path.explode("tests/kernel_shapes.txt"))).filterNot(s => s.isEmpty || s.startsWith("#"))
    val all = native.theories.flatMap(t => t.thms.map(e => (t.name, e)))
    val cases = selection.map { row =>
      val parts = row.split(" ", 2)
      val candidates = all.filter { case (at, e) => at == parts(0) &&
        (e.name == parts(1) || e.name.endsWith("." + parts(1))) }
      val class_matches = candidates.filter(_._2.name.contains("_class."))
      val matches = if (class_matches.nonEmpty) class_matches else candidates
      if (matches.size != 1) error("Ambiguous/missing fixture " + row + ": " + matches.map(_._2.name))
      val (at, e) = matches.head
      JSON.Object("theory" -> at, "name" -> e.name, "native" -> prop(e.the_content.prop))
    }
    if (cases.size != 50 || selection.distinct.size != 50) error("Expected fifty distinct fixtures")
    val class_definitions = native.theories.flatMap(_.axioms).flatMap { e =>
      e.the_content.prop.term match {
        case Term.App(Term.App(Term.Const("Pure.eq", _), Term.OFCLASS(_, cls)), _) =>
          Some(cls -> e.the_content.prop)
        case _ => None
      }
    }.toMap
    val theories = native.theories.map { t =>
      val axioms = t.axioms.map(e => e.name -> e.the_content.prop).toMap
      JSON.Object("name" -> t.name, "parents" -> t.parents,
        "classes" -> t.classes.map(e => JSON.Object("name" -> e.name,
          "parameters" -> e.the_content.params.map(_._1),
          "definition" -> class_definitions.get(e.name).map(prop).getOrElse(null))),
        "relations" -> t.classrel.map(r => List(r.class1, r.class2)),
        "arities" -> t.arities.map(a => JSON.Object("constructor" -> a.type_name,
          "domain" -> a.domain, "class" -> a.codomain)),
        "overloading" -> t.constdefs.filter(d => operators(d.name)).map(d =>
          JSON.Object("operator" -> d.name, "name" -> d.axiom_name,
            "native" -> prop(axioms(d.axiom_name)))))
    }
    val result = JSON.Object("release" -> "Isabelle2025-2", "session" -> "HOL",
      "theories" -> theories, "cases" -> cases)
    File.write(Bridge_Tool.home + Path.explode("build/i2-native.json"), JSON.Format(result) + "\n")
    Output.writeln("I2 native corpus: 50 statements and native class/arity/definition records")
  }
}
