package isabelle.isabelle_bridge

import isabelle._

/** Native, untranslated exports. Reading never starts a build. */
private[isabelle_bridge] object Export_Reader {
  case class Theory_Measurement(name: String, bytes: Long, seconds: Double)
  case class Result(session: Export_Theory.Session, measurements: List[Theory_Measurement],
    seconds: Double)

  def owners(native: Export_Theory.Session, context: Export.Session_Context): Map[String, String] =
    native.theories.map { t =>
      val entry = context.get(t.name, Export.THEORY_PREFIX + "parents").getOrElse(
        error("Missing theory ownership export: " + t.name))
      // Recording in a session rooted at Pure changes the database holding
      // the export, not the native owner of an imported HOL theory.
      t.name -> context.sessions_structure.theory_qualifier(t.name)
    }.toMap

  def build(options: Options, sessions: List[String], dirs: List[Path] = Nil,
    progress: Progress = new Progress): Unit = {
    if (sessions.isEmpty) error("No sessions to build")
    // A deliberate export build must replace even an existing ordinary heap.
    Build.build(options + "export_theory=true",
      selection = Sessions.Selection(sessions = sessions), dirs = dirs,
      fresh_build = true, max_jobs = Some(1), progress = progress).check
  }

  def read(options: Options, session: String, dirs: List[Path] = Nil,
    progress: Progress = new Progress): Result = {
    val background = Sessions.background(options, session, dirs = dirs).check_errors
    using(Export.open_session_context(Store(options), background)) { context =>
      def incomplete(detail: String): Nothing =
        error("Incomplete export_theory data for " + quote(session) + ": " + detail +
          ". Rebuild with python scripts/isabelle.py run build -f -o export_theory" +
          dirs.map(dir => " -d " + Bash.string(dir.implode)).mkString + " " + Bash.string(session))

      val names = Export_Theory.theory_names(context)
      if (names.isEmpty) incomplete("no theory exports")

      // The pinned API reports the start of each read. Measure that interval;
      // the last interval also contains read_session's graph construction.
      val start = System.nanoTime()
      var starts = List.empty[(String, Long)]
      val read_progress = new Progress {
        override def output(messages: Progress.Output): Unit = {
          val prefix = "Reading theory "
          for (msg <- messages) {
            val message = msg.message.text
            if (message.startsWith(prefix))
              starts ::= (message.substring(prefix.length), System.nanoTime())
          }
          progress.output(messages)
        }
      }
      val result = Export_Theory.read_session(context, progress = read_progress)
      val end = System.nanoTime()
      for (theory <- result.theories) {
        val entities = theory.types.map(_.content) ::: theory.consts.map(_.content) :::
          theory.axioms.map(_.content) ::: theory.thms.map(_.content) :::
          theory.classes.map(_.content)
        if (entities.exists(_.isEmpty)) incomplete("missing entity content in " + theory.name)
      }

      val sizes = context.entry_names().filter(_.name.startsWith(Export.THEORY_PREFIX))
        .groupBy(_.theory).view.mapValues(entries => entries.map { entry =>
          context.get(entry.theory, entry.name).get.bytes.size
        }.sum).toMap
      val ordered = starts.reverse
      val ends = ordered.drop(1).map(_._2) ::: List(end)
      val measurements = ordered.zip(ends).map { case ((name, begin), finish) =>
        Theory_Measurement(name, sizes.getOrElse(name, 0L), (finish - begin) / 1e9)
      }
      Result(result, measurements, (end - start) / 1e9)
    }
  }

  def write_measurements(result: Result, path: Path): Unit = {
    val theories = result.session.theories.map(t => t.name -> t).toMap
    val rows = result.measurements.map { m =>
      val t = theories(m.name)
      JSON.Object("theory" -> m.name, "export_bytes" -> m.bytes, "read_seconds" -> m.seconds,
        "types" -> t.types.size, "constants" -> t.consts.size, "axioms" -> t.axioms.size,
        "theorems" -> t.thms.size, "classes" -> t.classes.size, "class_relations" -> t.classrel.size,
        "arities" -> t.arities.size, "constant_definitions" -> t.constdefs.size,
        "type_definitions" -> t.typedefs.size)
    }
    Isabelle_System.make_directory(path.dir)
    File.write(path, JSON.Format(JSON.Object("release" -> Isabelle_System.getenv("ISABELLE_NAME"),
      "session" -> result.session.name, "read_seconds" -> result.seconds, "theories" -> rows)) + "\n")
  }
}
