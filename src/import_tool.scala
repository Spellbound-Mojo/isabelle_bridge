/* Standard OpenTheory replay through a generated Isabelle theory. */
package isabelle.isabelle_bridge

import isabelle._
import java.nio.file.Files
import java.security.MessageDigest
import java.util.HexFormat
import scala.collection.mutable

object Import_Tool {
  private def quoted(s: String): String = {
    if (s.exists(c => c < ' ' || c == 127)) error("Control character in import path")
    "\"" + s.replace("\\", "\\\\").replace("\"", "\\\"") + "\""
  }

  val isabelle_tool =
    Isabelle_Tool("opentheory_import", "replay a standard OpenTheory article in Isabelle",
      Scala_Project.here, { args =>
        var mapping = "Main"
        var locale = ""
        val getopts = Getopts("""
Usage: isabelle opentheory_import [-T MAPPING_THEORY] [-L LOCALE] ARTICLE THEORY_NAME

  -T THEORY  existing mapping theory (default: Main); a local theory path
             can register OpenTheory_Article.map_type, map_const and add_fact
  -L LOCALE  enter this locale from the mapping theory, with its registered
             fixed parameters and checked local evidence

  Check the article using Isabelle's kernel and write THEORY_NAME.thy,
  THEORY_NAME.art and THEORY_NAME.json in the current directory. Existing
  output files are refused. Unknown symbols and unproved axioms are refused.
  Use scripts/isabelle.py to run the pinned release in the isolated home.
""", "T:" -> (arg => mapping = arg), "L:" -> (arg => locale = arg))
        val (article, name) = getopts(args) match {
          case List(a, n) => (Path.explode(a).absolute, n)
          case _ => getopts.usage()
        }
        if (!name.matches("[A-Za-z][A-Za-z0-9_]*")) error("Expected a simple result theory name")
        if (!article.is_file) error("Article does not exist: " + article)
        if (article.file.length() > 16L * 1024 * 1024) error("Article exceeds the 16 MiB reader limit")
        val outputs = List("thy", "art", "json").map(ext => Path.basic(name).ext(ext).absolute)
        outputs.foreach(p => if (p.file.exists()) error("Output already exists: " + p))
        val local_mapping = Path.explode(mapping)
        val mapping_name =
          if (local_mapping.ext("thy").is_file) local_mapping.absolute.implode
          else if (mapping.endsWith(".thy") && local_mapping.is_file)
            local_mapping.absolute.drop_ext.implode
          else mapping
        val imports = List("OpenTheory_Import.OpenTheory_Import", mapping_name).distinct.map(quoted).mkString(" ")
        val theory = "theory " + name + "\nimports " + imports + "\nbegin\n\n" +
          (if (locale.isEmpty) "" else "context " + quoted(locale) + "\nbegin\n\n") +
          "opentheory_article " + quoted(name + ".art") + "\n\nend\n"
          + (if (locale.isEmpty) "" else "\nend\n")
        val started = Time.now()
        val progress = new Console_Progress()
        val source = using(Files.newInputStream(article.java_path))(_.readNBytes(16 * 1024 * 1024 + 1))
        if (source.length > 16 * 1024 * 1024) error("Article exceeds the 16 MiB reader limit")
        val digest = HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(source))
        Isabelle_System.with_tmp_dir("opentheory_import") { dir =>
          val session = "OpenTheory_Result_" + name
          File.write(dir + Path.basic("ROOT"), "session " + session + " = OpenTheory_Import +\n" +
            "  options [document = false, threads = 2, parallel_proofs = 1]\n" +
            (if (Path.explode(mapping_name).ext("thy").is_file)
              "  directories " + quoted(Path.explode(mapping_name).dir.implode) + "\n" else "") +
            "  theories " + name + "\n")
          File.write(dir + Path.basic(name).ext("thy"), theory)
          Files.write((dir + Path.basic(name).ext("art")).java_path, source)
          val result = Build.build(Options.init(),
            selection = Sessions.Selection(sessions = List(session)), progress = progress,
            dirs = List(Bridge_Tool.home + Path.basic("thys"), dir), max_jobs = Some(1))
          if (!result.ok) Build.print_log(Options.init(), result.unfinished, progress = progress)
          result.check
          val report = JSON.Object("passed" -> true, "release" -> "Isabelle2025-2",
            "article" -> article.implode, "article_sha256" -> digest,
            "article_bytes" -> source.length, "mapping_theory" -> mapping_name,
            "locale" -> locale,
            "theory" -> name, "seconds" -> (Time.now() - started).seconds,
            "interpretation" -> "explicit checked mappings and locale assumptions; no new axioms")
          File.write(dir + Path.basic(name).ext("json"), JSON.Format(report) + "\n")
          val created = mutable.ListBuffer.empty[Path]
          try {
            outputs.foreach { output =>
              Files.copy((dir + output.base).java_path, output.java_path)
              created += output
            }
          }
          catch {
            case exn: Throwable =>
              created.reverseIterator.foreach(p => Files.deleteIfExists(p.java_path))
              throw exn
          }
          progress.echo("opentheory_import: checked " + outputs.head.implode)
        }
      })
}
