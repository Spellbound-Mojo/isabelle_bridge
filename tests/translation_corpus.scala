package isabelle.isabelle_bridge

import isabelle._

/** Test-only JSON interchange with the independent Python reference. */
object Translation_Corpus {
  private def check(ok: Boolean, message: String): Unit =
    if (!ok) error("Translation corpus: " + message)

  private def index(value: Option[Int]): Any = value match {
    case Some(i) => i
    case None => null
  }
  private def target_type(t: Statement_Syntax.Typ): Any = {
    import Statement_Syntax._
    t match {
      case Prop => List("prop")
      case Arrow(a, b) => List("arrow", target_type(a), target_type(b))
      case Itself(a) => List("itself", target_type(a))
      case Type_Constant(n, a) => List("type", n, a.map(target_type))
      case Type_Variable(v, s) =>
        List("var", if (v.index.isDefined) "schematic" else "free", v.name, index(v.index), s)
    }
  }
  private def target_term(t: Statement_Syntax.Expr): Any = {
    import Statement_Syntax._
    t match {
      case Constant(symbol, ts, _) =>
        val (kind, name) = symbol match {
          case Core(n) => ("core", n)
          case Imported(n) => ("imported", n)
          case Class_Predicate(n) => ("class", n)
          case Description => ("description", "HOL.The")
        }
        List("const", kind, name, ts.map(target_type))
      case Bound(i, _) => List("bound", i)
      case Abs(ty, b) => List("abs", target_type(ty), target_term(b))
      case App(f, x, _) => List("app", target_term(f), target_term(x))
      case _: Free => error("Unclosed translated statement")
    }
  }

  private def well_scoped(t: Statement_Syntax.Expr,
    env: List[Statement_Syntax.Typ] = Nil): Unit = {
    import Statement_Syntax._
    t match {
      case Bound(i, ty) => check(i >= 0 && i < env.size && env(i) == ty, "bound variable type")
      case Abs(ty, b) => well_scoped(b, ty :: env)
      case App(f, x, ty) =>
        check(f.typ == Arrow(x.typ, ty), "application type")
        well_scoped(f, env)
        well_scoped(x, env)
      case _: Free => error("Unclosed translated statement")
      case _ => ()
    }
  }

  def main(args: Array[String]): Unit = Command_Line.tool {
    val options = Options.init() + "threads=4"
    val dirs = List(Bridge_Tool.home + Path.explode("tests/fixtures"))
    val background = Sessions.background(options, "Bridge_Translation_Test", dirs = dirs)
    val start = System.nanoTime()
    val all = using(Export.open_session_context(Store(options), background)) { context =>
      Export_Theory.read_session(context, session_stack = true)
    }
    val read_seconds = (System.nanoTime() - start) / 1e9
    val translator = new Translate.Translator(Translate.Signature.from_theories(all.theories))
    val entries = all.theories.flatMap(t => t.thms.map(e => e.name -> (t.name, e))).toMap
    val selected = Library.trim_split_lines(
      File.read(Bridge_Tool.home + Path.explode("tests/selected_theorems.txt")))
      .filterNot(s => s.isEmpty || s.startsWith("#"))
    check(selected.size == 200 && selected.distinct.size == 200, "selected count")
    val generated = entries.keys.filter(_.startsWith("Translation_Fixture.generated_")).toList.sorted
    check(generated.size == 200, "generated count")
    Translate_Test.unit(Translate.Signature.from_theories(all.theories))

    val translation_start = System.nanoTime()
    val measurements = scala.collection.mutable.Map.empty[String, (Int, Long, Double)]
    val rows = (selected.map("selected" -> _) ::: generated.map("generated" -> _)).map {
      case (group, name) =>
        val case_start = System.nanoTime()
        val (theory, entity) = entries.getOrElse(name, error("Missing selected theorem " + name))
        val session = if (group == "generated") "Bridge_Translation_Test" else "HOL"
        val translated = try { translator.theorem(session, theory, entity) }
          catch { case exn: Translate.Refusal => error(name + ": " + exn.getMessage) }
        check(translated.formula.term.typ == Statement_Syntax.Prop, "proposition type")
        well_scoped(translated.formula.term)
        check(translated.dependencies == entity.the_content.deps, "dependency fidelity")
        check(translated.source.position == entity.pos, "position fidelity")
        check(translated.source.session == session && translated.source.theory == theory &&
          translated.source.theorem == entity.name, "source identity fidelity")
        translated.definitions.foreach(d => well_scoped(d.body))
        val prop = entity.the_content.prop
        val row = JSON.Object(
          "group" -> group,
          "source" -> JSON.Object("prover" -> translated.source.prover,
            "release" -> translated.source.release, "session" -> session,
            "theory" -> theory, "theorem" -> name),
          "native" -> JSON.Object("types" -> prop.typargs.map { case (n, s) =>
              Native_Syntax.typ(Term.TFree(n, s)) }, "term" -> Native_Syntax.term(prop.term)),
          "translated" -> JSON.Object("types" -> translated.formula.types.map(target_type),
            "term" -> target_term(translated.formula.term)))
        val bytes = Bytes(JSON.Format(row)).size
        val seconds = (System.nanoTime() - case_start) / 1e9
        val (count, previous_bytes, previous_seconds) = measurements.getOrElse(theory, (0, 0L, 0.0))
        measurements(theory) = (count + 1, previous_bytes + bytes, previous_seconds + seconds)
        row
    }
    val translation_seconds = (System.nanoTime() - translation_start) / 1e9
    val directory = Bridge_Tool.home + Path.explode("build")
    Isabelle_System.make_directory(directory)
    val text = JSON.Format(JSON.Object("release" -> Isabelle_System.getenv("ISABELLE_NAME"),
      "cases" -> rows)) + "\n"
    File.write(directory + Path.basic("translation-corpus.json"), text)
    File.write(directory + Path.basic("translation-report.json"), JSON.Format(JSON.Object(
      "release" -> Isabelle_System.getenv("ISABELLE_NAME"), "selected" -> selected.size,
      "generated" -> generated.size, "read_seconds" -> read_seconds,
      "translation_and_encoding_seconds" -> translation_seconds,
      "test_corpus_bytes" -> Bytes(text).size,
      "theories" -> measurements.toList.sortBy(_._1).map { case (theory, (count, bytes, seconds)) =>
        JSON.Object("theory" -> theory, "cases" -> count, "test_row_bytes" -> bytes,
          "translation_and_encoding_seconds" -> seconds)
      })) + "\n")
    Output.writeln("Translation: unit cases, 200 generated and 200 selected theorems passed")
  }
}
