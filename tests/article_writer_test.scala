package isabelle.isabelle_bridge

import isabelle._

object Article_Writer_Test {
  import Statement_Syntax._

  private def check(ok: Boolean, message: String): Unit =
    if (!ok) error("Article writer: " + message)

  private def refused(message: String)(body: => Unit): Unit =
    Exn.capture(body) match {
      case Exn.Exn(_: Article_Writer.Refusal) => ()
      case _ => error("Article writer: expected refusal of " + message)
    }

  def main(args: Array[String]): Unit = Command_Line.tool {
    val source = Source("Isabelle", "Isabelle2025-2", "Fixture", "Fixture.Test", "", Nil)
    val a = Type_Variable(Variable("'a"), Nil)
    val function = Arrow(a, a)
    val identity = Constant(Imported("Fixture.identity"), List(a), function)
    val equation = app(app(core("eq", List(a)), app(identity, Bound(0, a))), Bound(0, a))
    val quantified = app(core("forall", List(a)), Abs(a, equation))
    def fixture(): String = {
      val writer = new Article_Writer.Writer
      writer.definition("Fixture.identity", Abs(a, Bound(0, a)))
      writer.statement(Statement(source.copy(theorem = "Fixture.identity_apply"),
        Formula(List(a), quantified), Nil, Nil))
      val nested = Abs(Prop, Abs(Prop, Bound(1, Prop)))
      val capture = app(app(core("eq", List(nested.typ)), nested), nested)
      writer.statement(Statement(source.copy(theorem = "Fixture.capture"),
        Formula(Nil, capture), Nil, Nil))
      val conjunction = app(app(core("and"), core("true")), core("true"))
      writer.statement(Statement(source.copy(theorem = "Fixture.conjunction"),
        Formula(Nil, conjunction), Nil, Nil))
      writer.result
    }
    val text = fixture()
    check(text == fixture(), "identical bytes for repeated export")
    check(text.startsWith("6\nversion\n\"opentheory.extended.1\"\npragma\n"), "exact header")
    check(text.linesIterator.count(_ == "source") == 3, "source for every theorem")
    check(text.linesIterator.count(_ == "axiom") == 3, "statement-tier assumptions")
    check(text.linesIterator.count(_ == "thm") == 3, "one export per theorem")
    check(text.contains("\"Data.Bool./\\\\\"\n"), "canonical connective name escaping")
    check(Article_Writer.name("A.quoted\"\\name") == "\"A.quoted\\\"\\\\name\"",
      "literal quote and backslash escaping")
    check(Article_Writer.variable_name(Variable("a.λ")) !=
      Article_Writer.variable_name(Variable("a.λ", Some(0))), "variable kinds stay distinct")
    refused("newline in name") { Article_Writer.name("a\nb") }
    refused("malformed Unicode") { Article_Writer.variable_name(Variable("\ud800")) }
    refused("loose bound") {
      new Article_Writer.Writer().statement(Statement(source.copy(theorem = "bad"),
        Formula(Nil, Bound(0, Prop)), Nil, Nil))
    }
    refused("unused parameter") {
      new Article_Writer.Writer().statement(Statement(source.copy(theorem = "bad"),
        Formula(List(a), core("true")), Nil, Nil))
    }
    refused("ill-typed application") {
      new Article_Writer.Writer().statement(Statement(source.copy(theorem = "bad"),
        Formula(Nil, App(core("true"), core("true"), Prop)), Nil, Nil))
    }
    val failed = new Article_Writer.Writer
    refused("bad definition name") { failed.definition("bad\nname", core("true")) }
    refused("publication after failure") { failed.result }
    val directory = Bridge_Tool.home + Path.explode("build/article-writer")
    Isabelle_System.make_directory(directory)
    File.write(directory + Path.basic("core.art"), text)
    val extended = new Article_Writer.Writer
    val carrier = Type_Constant("Fixture.carrier", Nil)
    extended.type_declaration("Fixture.carrier", Nil)
    extended.constant_declaration("Fixture.point", a, overloaded = true)
    extended.class_definition("Fixture.pointed", Nil, List("Fixture.point"), core("true"))
    extended.constant_declaration("Fixture.value", carrier, overloaded = false)
    extended.instance_definition("Fixture.point", List(carrier),
      Constant(Imported("Fixture.value"), Nil, carrier))
    val member = app(class_predicate("Fixture.pointed", carrier), core("type", List(carrier)))
    extended.instance("Fixture.carrier", Nil, "Fixture.pointed",
      Statement(source.copy(theorem = "Fixture.carrier_pointed"), Formula(Nil, member), Nil, Nil))
    val singleton_witness = app(app(core("eq", List(Prop)), core("true")), core("true"))
    extended.type_definition("Fixture.singleton", "Fixture.singleton_abs", "Fixture.singleton_rep", Nil,
      Statement(source.copy(theorem = "Fixture.singleton_inhabited"), Formula(Nil, singleton_witness), Nil, Nil))
    val extended_text = extended.result
    for (command <- List("overloadedConst", "defineClass", "defineInstance", "instance", "defineTypeOp"))
      check(extended_text.linesIterator.count(_ == command) == 1, "one " + command)
    File.write(directory + Path.basic("extended.art"), extended_text)
    // A constrained parameter must reach the reader inside the predicate;
    // defineTypeOp itself continues to carry the standard ordered name list.
    val sorted = Type_Variable(Variable("'sorted"), List("Fixture.marker"))
    val sorted_rep = Arrow(sorted, sorted)
    val sorted_value = Abs(sorted, Bound(0, sorted))
    val sorted_predicate = Abs(sorted_rep,
      app(app(core("eq", List(sorted_rep)), Bound(0, sorted_rep)), Bound(0, sorted_rep)))
    val sorted_witness = Statement(source.copy(theorem = "Fixture.sorted_inhabited"),
      Formula(List(sorted), App(sorted_predicate, sorted_value, Prop)), Nil, Nil)
    def sorted_fixture(extension: Int): String = {
      val writer = new Article_Writer.Writer(extension)
      writer.class_definition("Fixture.marker", Nil, Nil, core("true"))
      val inhabited_sort = app(class_predicate("Fixture.marker", Prop), core("type", List(Prop)))
      writer.instance("bool", Nil, "Fixture.marker",
        Statement(source.copy(theorem = "Fixture.marker_bool"), Formula(Nil, inhabited_sort), Nil, Nil))
      writer.type_definition("Fixture.sorted", "Fixture.sorted_abs", "Fixture.sorted_rep",
        List(sorted), sorted_witness)
      writer.result
    }
    for (extension <- 1 to 3) {
      val article = sorted_fixture(extension)
      check(article == sorted_fixture(extension), "deterministic sorted typedef")
      check(article.linesIterator.count(_ == "defineTypeOp") == 1, "sorted typedef command")
      check(article.contains("sortedVarType\n"), "typedef constraint retained")
      File.write(directory + Path.basic("sorted_typedef_" + extension + ".art"), article)
    }
    for (parameters <- List(Nil, List(sorted, sorted), List(sorted.copy(sort = Nil))))
      refused("missing, duplicate, or changed typedef parameter") {
        new Article_Writer.Writer().type_definition("bad", "bad_abs", "bad_rep",
          parameters, sorted_witness)
      }
    // Native typedef witnesses put the representation value before the set.
    // In particular a set of function values must not become the carrier.
    val rep = Arrow(Prop, Prop)
    val set = Type_Constant("Set.set", List(rep))
    val set_member = Constant(Imported("Set.member"), List(rep), Arrow(rep, Arrow(set, Prop)))
    val value = Abs(Prop, Bound(0, Prop))
    val collect = Constant(Imported("Set.Collect"), List(rep), Arrow(Arrow(rep, Prop), set))
    val subset = app(collect, Abs(rep, core("true")))
    val membership = app(app(set_member, value), subset)
    val native_witness = Statement(source.copy(theorem = "Fixture.function_typedef"),
      Formula(Nil, membership), Nil, Nil)
    val normalized = Statement_Articles.typedef_witness(rep, Nil, native_witness)
    normalized.formula.term match {
      case App(predicate @ Abs(domain, _), argument, Prop) =>
        check(domain == rep && argument == value, "typedef representation value and domain")
        check(new Builder(_ => ()).apply(predicate, argument) == membership,
          "typedef witness is preserved by beta conversion")
      case _ => error("Native typedef did not expose its predicate")
    }
    check(normalized.source == native_witness.source, "typedef witness source preserved")
    val phantom_a = Type_Variable(Variable("'phantom_a"), List("Fixture.marker"))
    val phantom_c = Type_Variable(Variable("'phantom_c"), Nil)
    val phantom = Statement_Articles.typedef_witness(rep, List(phantom_a, phantom_c), native_witness)
    phantom.formula.term match {
      case App(predicate @ Abs(domain, _), argument, Prop) =>
        check(domain == rep && argument == value, "phantom parameters preserve representation")
        check(new Builder(_ => ()).apply(predicate, argument) == membership,
          "phantom retention beta-converts to the audited witness")
      case _ => error("Phantom typedef did not expose its predicate")
    }
    check(phantom.source == native_witness.source, "phantom witness source preserved")
    check(phantom.formula.types == List(phantom_a, phantom_c), "phantom sorts and order retained")
    for (parameters <- List(List(phantom_a, phantom_a),
        List(phantom_a, phantom_a.copy(sort = Nil))))
      Exn.capture(Statement_Articles.typedef_witness(rep, parameters, native_witness)) match {
        case Exn.Exn(_) => ()
        case _ => error("Ambiguous phantom parameter identities must be refused")
      }
    for (invalid <- List(Prop, set))
      Exn.capture(Statement_Articles.typedef_witness(invalid, Nil, native_witness)) match {
        case Exn.Exn(_) => ()
        case _ => error("Typedef representation mismatch must be refused")
      }
    val relations = new Article_Writer.Writer(2)
    relations.class_definition("Fixture.early", Nil, Nil, core("true"))
    relations.class_definition("Fixture.later", Nil, Nil, core("true"))
    val premise = app(class_predicate("Fixture.early", a), core("type", List(a)))
    val conclusion = app(class_predicate("Fixture.later", a), core("type", List(a)))
    val implication = app(app(core("imp"), premise), conclusion)
    val witness = Statement(source.copy(theorem = "Fixture.later_relation"),
      Formula(List(a), implication), Nil, Nil)
    relations.class_relation("Fixture.early", "Fixture.later", witness)
    check(relations.result.startsWith("6\nversion\n\"opentheory.extended.2\"\npragma\n"),
      "class-relation version header")
    check(relations.result.linesIterator.count(_ == "classRelation") == 1,
      "class relation command")
    File.write(directory + Path.basic("relations.art"), relations.result)
    val functions = new Article_Writer.Writer
    functions.class_definition("Fixture.function", Nil, Nil, core("true"))
    val b = Type_Variable(Variable("'b"), List("Fixture.function"))
    val pointwise = Arrow(a, b)
    val function_member = app(class_predicate("Fixture.function", pointwise), core("type", List(pointwise)))
    functions.instance("->", List(Nil, List("Fixture.function")), "Fixture.function",
      Statement(source.copy(theorem = "Fixture.function_instance"), Formula(List(a, b), function_member), Nil, Nil))
    File.write(directory + Path.basic("functions.art"), functions.result)
    refused("class relation under version 1") {
      new Article_Writer.Writer().class_relation("Fixture.early", "Fixture.later", witness)
    }
    refused("non-propositional class axiom") {
      new Article_Writer.Writer().class_definition("bad", Nil, Nil, Abs(a, Bound(0, a)))
    }
    val collisions = List("Product_Type.prod" -> List("type", "constant"),
      "Sum_Type.sum" -> List("type", "constant"),
      "Finite_Set.finite" -> List("class", "constant"),
      "Typerep.typerep" -> List("class", "type"))
    val owners = collisions.flatMap { case (n, kinds) => kinds.map(k => (k, n) -> "HOL") }.toMap
    val qualified = Native_Names("Isabelle2025-2", owners)
    check(qualified.cls("Finite_Set.finite") == "Isabelle.Isabelle2025-2.HOL.class.Finite_Set.finite",
      "recoverable native name with owner and namespace")
    check(Native_Names("next", owners).cls("Finite_Set.finite") != qualified.cls("Finite_Set.finite"),
      "release identity")
    check(Native_Names("a.b", owners.updated(("class", "Finite_Set.finite"), "c"))
      .cls("Finite_Set.finite") != Native_Names("a", owners.updated(("class", "Finite_Set.finite"), "b.c"))
      .cls("Finite_Set.finite"), "unambiguous qualification components")
    check(Native_Names("a%2Eb", owners).cls("Finite_Set.finite") !=
      Native_Names("a.b", owners).cls("Finite_Set.finite"), "escape marker encoded injectively")
    check(qualified.typ("Set.set") == "Set.set" && qualified.typ("->") == "->" &&
      qualified.constant("HOL.The") == "HOL.The" && qualified.constant("Nat.Zero_Rep") == "Nat.Zero_Rep" &&
      qualified.cls("HOL.type") == "HOL.type",
      "explicit foundation mapping keys")
    refused("missing declaration owner") { qualified.constant("Unknown.symbol") }
    def qualified_fixture(reverse: Boolean): String = {
      val writer = new Article_Writer.Writer(2, qualified)
      val entries = collisions.flatMap { case (n, kinds) => kinds.map(k => (k, n)) }
      for ((kind, n) <- (if (reverse) entries.reverse else entries)) kind match {
        case "type" => writer.type_declaration(n, Nil)
        case "constant" => writer.definition(n, core("true"))
        case "class" => writer.class_definition(n, Nil, Nil, core("true"))
      }
      for ((n, kinds) <- collisions; kind <- kinds) {
        val expr = kind match {
          case "type" =>
            val ty = Type_Constant(n, Nil)
            app(core("forall", List(ty)), Abs(ty, app(app(core("eq", List(ty)), Bound(0, ty)), Bound(0, ty))))
          case "constant" => Constant(Imported(n), Nil, Prop)
          case "class" => app(class_predicate(n, Prop), core("type", List(Prop)))
        }
        writer.statement(Statement(source.copy(theorem = n + "." + kind), Formula(Nil, expr), Nil, Nil))
      }
      writer.result
    }
    File.write(directory + Path.basic("names.art"), qualified_fixture(false))
    File.write(directory + Path.basic("names_reverse.art"), qualified_fixture(true))
    Output.writeln("Article writer: deterministic encoding and malformed-input refusals passed")
  }
}
