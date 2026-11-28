package isabelle.isabelle_bridge

import isabelle._
import scala.collection.mutable

/** Read-only I1.4 compatibility audit of the full, previously audited corpus. */
object Article_Preflight {
  def main(args: Array[String]): Unit = Command_Line.tool {
    val options = Options.init() + "threads=4"
    val background = Sessions.background(options, "HOL").check_errors
    val started = System.nanoTime()
    val (native, own, owners) = using(Export.open_session_context(Store(options), background)) { context =>
      val native = Export_Theory.read_session(context, session_stack = true)
      (native, Export_Theory.theory_names(context).toSet, Export_Reader.owners(native, context))
    }
    val audit = Derivation_Audit.read(Bridge_Tool.home + Path.explode("build/audit-HOL.yxml"))
    val plan = Definition_Plan.build(native, audit, owners)
    val translator = new Translate.Translator(Translate.Signature.from_theories(native.theories))
    import Statement_Syntax._
    def type_variables(t: Typ): Set[Type_Variable] = t match {
      case v: Type_Variable => Set(v)
      case Arrow(a, b) => type_variables(a) ++ type_variables(b)
      case Itself(a) => type_variables(a)
      case Type_Constant(_, ts) => ts.flatMap(type_variables).toSet
      case Prop => Set.empty
    }
    def variables(t: Expr): Set[Type_Variable] = type_variables(t.typ) ++ (t match {
      case Constant(_, ts, _) => ts.flatMap(type_variables).toSet
      case Abs(_, body) => variables(body)
      case App(f, x, _) => variables(f) ++ variables(x)
      case _ => Set.empty[Type_Variable]
    })
    val failures = mutable.ListBuffer.empty[Any]
    val unused = mutable.ListBuffer.empty[Any]
    var count = 0
    for (theory <- plan.theories if own(theory.name); entity <- theory.accepted) {
      try {
        val statement = translator.theorem("HOL", theory.name, entity)
        val missing = statement.formula.types.filterNot(variables(statement.formula.term))
        if (missing.nonEmpty) unused += JSON.Object("theorem" -> entity.name,
          "parameters" -> missing.map(_.toString))
        count += 1
      }
      catch { case exn: Translate.Refusal =>
        failures += JSON.Object("theorem" -> entity.name, "reason" -> exn.getMessage)
      }
    }
    val typedefs = plan.nodes.values.filter(_.kind == "type_definition").toList.sortBy(_.id).map { n =>
      JSON.Object("name" -> n.id, "representation" -> n.type_definition.get.rep_type.toString,
        "abstract" -> n.type_definition.get.abs_type.toString,
        "witness_types" -> n.witness.get.prop.typargs.map { case (name, sort) =>
          JSON.Object("name" -> name, "sort" -> sort)
        })
    }
    val foundation = plan.nodes("axiom:Pure.reflexive")
    val writer = new Article_Writer.Writer
    writer.statement(Statement(foundation.source, translator.proposition(foundation.axiom.get), Nil, Nil))
    val directory = Bridge_Tool.home + Path.explode("build/article-writer")
    Isabelle_System.make_directory(directory)
    File.write(directory + Path.basic("foundation.art"), writer.result)
    val excluded = plan.theories.filter(t => own(t.name)).flatMap(_.excluded)
    val result = JSON.Object("release" -> Isabelle_System.getenv("ISABELLE_NAME"),
      "translated" -> count, "refusals" -> failures.toList, "unused_parameters" -> unused.toList,
      "excluded" -> excluded.size, "typedefs" -> typedefs,
      "read_plan_translate_seconds" -> ((System.nanoTime() - started) / 1e9))
    File.write(Bridge_Tool.home + Path.explode("build/article-preflight.json"),
      JSON.Format(result) + "\n")
    Output.writeln("Article preflight: " + count + " translated, " + failures.size +
      " refused, " + unused.size + " with unused type parameters")
    if (count != 33641 || failures.nonEmpty || unused.nonEmpty || excluded.size != 32)
      error("The full HOL article preflight did not meet its pinned expectations")
  }
}
