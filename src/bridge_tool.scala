/* The pinned Isabelle/HOL statement exporter. */
package isabelle.isabelle_bridge

import isabelle._
import scala.collection.mutable

object Bridge_Tool {
  def home: Path = Path.explode("$ISABELLE_BRIDGE_HOME")

  private[isabelle_bridge] def audit_session(options: Options, background: Sessions.Background,
    native: Export_Theory.Session, progress: Progress): Derivation_Audit.Result = {
    val output = home + Path.explode("build") + Path.basic("audit-" + native.name + ".yxml")
    Isabelle_System.make_directory(output.dir)
    if (output.is_file) {
      val cached = Exn.capture {
        val a = Derivation_Audit.read(output)
        native.theories.foreach(a.validate)
        a
      }
      cached match { case Exn.Res(a) => return a; case _ => () }
    }
    val temporary = output.ext("tmp")
    val environment = new java.util.HashMap(Isabelle_System.Settings.env())
    environment.put("BRIDGE_AUDIT_OUTPUT", temporary.implode)
    environment.put("BRIDGE_AUDIT_VERIFY", "1")
    val expression = "Context.put_generic_context (SOME (Context.Theory (Thy_Info.get_theory " +
      ML_Syntax.print_string_bytes(native.theories.last.name) + "))); " +
      "ML_Context.eval_file ML_Compiler.flags (Path.explode " +
      ML_Syntax.print_string_bytes((home + Path.explode("src/derivation_audit.ML")).implode) + ")"
    ML_Process(options, background, Store(options).session_heaps(background, logic = native.name),
      args = List("--eval", expression), cwd = home, env = environment).result(
      progress_stdout = progress.echo(_), progress_stderr = progress.echo(_)).check
    val result = Derivation_Audit.read(temporary)
    native.theories.foreach(result.validate)
    File.write(output, File.read(temporary))
    temporary.file.delete()
    result
  }

  val isabelle_tool =
    Isabelle_Tool("opentheory_export", "export theories as extended OpenTheory articles",
      Scala_Project.here, { args =>
        var options = Options.init()
        val dirs = mutable.ListBuffer.empty[Path]
        var output = Path.explode("build/articles")
        var selected = Set.empty[String]
        val getopts = Getopts("""
Usage: isabelle opentheory_export [OPTIONS] SESSIONS ...

  Options are:
    -o OPTION    override Isabelle system OPTION (via NAME=VAL or NAME)
    -d DIR       include a session directory
    -O DIR       output directory (default: build/articles)
    -t THEORIES  comma-separated theory names (default: all session theories)

  Export statements or recorded proofs with definitions, checked native
  declaration witnesses, provenance and exclusion reports. Sessions require
  export_theory=true; proofs also require record_proofs=2 and export_proofs.
""",
          "o:" -> (arg => options = options + arg),
          "d:" -> (arg => dirs += Path.explode(arg)),
          "O:" -> (arg => output = Path.explode(arg)),
          "t:" -> (arg => selected ++= space_explode(',', arg).filter(_.nonEmpty)))
        val sessions = getopts(args)
        if (sessions.isEmpty) getopts.usage()
        val tier = options.string("opentheory_export_tier")
        if (tier != "statements" && tier != "proofs") error("Unknown opentheory_export_tier: " + tier)
        val progress = new Console_Progress()
        var found = Set.empty[String]
        for (session <- sessions.distinct) {
          val background = Sessions.background(options, session, dirs = dirs.toList).check_errors
          val (native, own, owners) = using(Export.open_session_context(Store(options), background)) { context =>
            val names = Export_Theory.theory_names(context).toSet
            if (names.isEmpty) error("No export_theory data for " + session + "; rebuild with -o export_theory")
            val native = Export_Theory.read_session(context, session_stack = true, progress = progress)
            (native, names, Export_Reader.owners(native, context))
          }
          val audited = audit_session(options, background, native, progress)
          val selection = if (selected.isEmpty) own else own.intersect(selected)
          found ++= selection
          val by_name = native.theories.map(t => t.name -> t).toMap
          val scope = mutable.Set.empty[String]
          val pending = mutable.Stack.from(selection)
          while (pending.nonEmpty) {
            val name = pending.pop()
            if (scope.add(name)) pending.pushAll(by_name(name).parents)
          }
          val scoped = native.copy(theory_graph = native.theory_graph.restrict(scope))
          val plan = Definition_Plan.build(scoped, audited, owners.filter { case (name, _) => scope(name) })
          val signature = Translate.Signature.from_theories(native.theories)
          val results = if (tier == "statements")
            Statement_Articles.write(scoped, plan, audited, selection, output, signature = Some(signature))
          else using(Export.open_session_context(Store(options), background)) { context =>
            Proof_Articles.write(scoped, plan, audited, selection, output, context, signature, progress = progress)
          }
          progress.echo("opentheory_export: " + session + ": " + results.size + " theories, " +
            results.map(_.theorems).sum + " " + tier + ", " + results.map(_.bytes).sum + " bytes")
        }
        if (selected.diff(found).nonEmpty)
          error("Selected theories are outside the requested sessions: " + commas(selected.diff(found).toList.sorted))
      })
}

class Tools extends Isabelle_Scala_Tools(Bridge_Tool.isabelle_tool, Import_Tool.isabelle_tool)
