package isabelle.isabelle_bridge

import isabelle._

object Translate_Test {
  private def check(ok: Boolean, message: String): Unit =
    if (!ok) error("Translation test: " + message)

  private def refused(body: => Any): Unit = Exn.capture(body) match {
    case Exn.Exn(_: Translate.Refusal) => ()
    case _ => error("Expected a translation refusal")
  }

  def unit(signature: Translate.Signature): Unit = {
    import Statement_Syntax._
    val translator = new Translate.Translator(signature)
    val bool = Term.Type("HOL.bool")
    val prop = Term.Type("prop")
    val a = Term.TFree("'a", List("HOL.type"))
    def arr(x: Term.Typ, y: Term.Typ) = Term.Type("fun", List(x, y))
    def tp(t: Term.Term) = Term.App(Term.Const("HOL.Trueprop"), t)
    def eq(ty: Term.Typ, x: Term.Term, y: Term.Term) =
      Term.App(Term.App(Term.Const("HOL.eq", List(ty)), x), y)
    def statement(t: Term.Term, args: List[(String, Term.Typ)] = Nil,
      types: List[(String, Term.Sort)] = Nil): Formula =
      translator.proposition(Export_Theory.Prop(types, args, t))

    check(translator.typ(bool) == Prop && translator.typ(prop) == Prop, "bool and prop")
    check(translator.typ(arr(bool, a)) == Arrow(Prop, Type_Variable(Variable("'a"), Nil)), "arrow")
    check(translator.typ(Term.Type("itself", List(a))) ==
      Itself(Type_Variable(Variable("'a"), Nil)), "itself")
    check(translator.typ(Term.Type("Nat.nat")) == Type_Constant("Nat.nat", Nil), "named types")
    check(translator.typ(Term.TFree("'a", List("HOL.type", "Fields.field"))) ==
      Type_Variable(Variable("'a"), List("Fields.field")), "sorts retain classes")
    check(translator.typ(Term.TVar(Term.Indexname("'a", 2), List("HOL.type"))) ==
      Type_Variable(Variable("'a", Some(2)), Nil), "schematic type identity")
    refused(translator.typ(Term.Type("fun", List(bool))))
    refused(translator.typ(Term.Type("missing")))
    refused(translator.typ(Term.TFree("'a", List("Missing.class"))))

    val p = Term.Free("p", bool)
    val q = Term.Free("q", bool)
    val definition = Definition_Plan.Equation(Export_Theory.Constdef("HOL.Not", "test.definition"),
      Export_Theory.Prop(Nil, List("p" -> bool, "q" -> bool), Term.Const("HOL.True")),
      Term.Const("HOL.Not"), List(p), p)
    check(translator.definition(definition) == Abs(Prop, Bound(0, Prop)),
      "definition arguments are abstracted rather than universally quantified")
    refused(translator.definition(definition.copy(rhs = q)))
    refused(translator.definition(definition.copy(arguments = List(p, p))))
    refused(translator.definition(definition.copy(head = Term.Const("HOL.True"))))
    val typed_definition = Definition_Plan.Equation(
      Export_Theory.Constdef("Finite_Set.class.finite", "test.type_witness_definition"),
      Export_Theory.Prop(List("'a" -> List("HOL.type")), Nil, tp(Term.Const("HOL.True"))),
      Term.Const("Finite_Set.class.finite", List(a)), List(Term.Const("Pure.type", List(a))),
      tp(Term.Const("HOL.True")))
    check(translator.definition(typed_definition) ==
      Abs(Itself(Type_Variable(Variable("'a"), Nil)), core("true")),
      "a class locale TYPE argument becomes the unused witness binder of Y-8")
    refused(translator.definition(typed_definition.copy(arguments = List(Term.Const("HOL.True")))))
    val identity = statement(tp(p), List("p" -> bool)).term
    check(identity == app(core("forall", List(Prop)), Abs(Prop, Bound(0, Prop))),
      "Trueprop erased and free variable generalized")
    val pureImp = Term.App(Term.App(Term.Const("Pure.imp"), tp(q)), tp(p))
    val ordered = statement(pureImp, List("p" -> bool, "q" -> bool)).term
    check(ordered == app(core("forall", List(Prop)), Abs(Prop,
      app(core("forall", List(Prop)), Abs(Prop,
        app(app(core("imp"), Bound(1, Prop)), Bound(0, Prop)))))),
      "quantifiers follow first occurrence, not the export argument list")
    val lambda = Term.Abs("p", bool, p)
    val capture = statement(tp(eq(arr(bool, bool), lambda, lambda)), List("p" -> bool)).term
    check(capture == app(core("forall", List(Prop)), Abs(Prop,
      app(app(core("eq", List(Arrow(Prop, Prop))), Abs(Prop, Bound(1, Prop))),
        Abs(Prop, Bound(1, Prop))))), "bound display names never capture free variables")
    val schematic = Term.Var(Term.Indexname("x", 3), bool)
    check(statement(tp(eq(bool, schematic, schematic))).term ==
      app(core("forall", List(Prop)), Abs(Prop,
        app(app(core("eq", List(Prop)), Bound(0, Prop)), Bound(0, Prop)))),
      "schematic term variables are universally quantified")
    val ofclass = statement(Term.OFCLASS(a, "Fields.field"), types = List("'a" -> List("HOL.type")))
    check(ofclass.term == app(class_predicate("Fields.field", ofclass.types.head),
      core("type", List(ofclass.types.head))), "OFCLASS becomes a predicate on TYPE")

    val aliases = signature.copy(types = signature.types +
      ("Test.alias" -> Export_Theory.Type(Export_Theory.No_Syntax, Nil, Some(bool))))
    check(new Translate.Translator(aliases).typ(Term.Type("Test.alias")) == Prop,
      "type abbreviations expand to their actual type")
    val other_class = new Translate.Translator(signature.copy(classes = signature.classes + "Test.type"))
    check(other_class.typ(Term.TFree("'a", List("Test.type", "HOL.type", "Test.type"))) ==
      Type_Variable(Variable("'a"), List("Test.type")), "only HOL.type is dropped from sorts")
    val retained = statement(tp(Term.Const("HOL.True")), types = List("'unused" -> List("Fields.field")))
    check(retained.types == List(Type_Variable(Variable("'unused"), List("Fields.field"))),
      "unused exported type parameters and their sorts are retained")

    val redex = Term.App(Term.Abs("x", bool, Term.Abs("y", bool, Term.Bound(1))), p)
    val reduced = statement(tp(eq(arr(bool, bool), redex, redex)), List("p" -> bool)).term
    check(reduced == capture, "beta substitution shifts indices without capturing variables")
    val fty = arr(bool, bool)
    val f = Term.Free("f", fty)
    val eta = Term.Abs("x", bool, Term.App(f, Term.Bound(0)))
    val eta_statement = statement(tp(eq(fty, f, eta)), List("f" -> fty)).term
    check(eta_statement == app(core("forall", List(Arrow(Prop, Prop))),
      Abs(Arrow(Prop, Prop), app(app(core("eq", List(Arrow(Prop, Prop))),
        Bound(0, Arrow(Prop, Prop))), Abs(Prop, app(Bound(1, Arrow(Prop, Prop)), Bound(0, Prop)))))),
      "eta-equivalent terms remain distinct")
    val mixed = statement(tp(eq(bool, Term.Free("x", bool),
      Term.Var(Term.Indexname("x", 0), bool))), List("x" -> bool)).term
    check(mixed == app(core("forall", List(Prop)), Abs(Prop,
      app(core("forall", List(Prop)), Abs(Prop,
        app(app(core("eq", List(Prop)), Bound(1, Prop)), Bound(0, Prop)))))),
      "free and schematic variables with the same printed name stay distinct")
    val trueprop_as_value = Term.Const("HOL.Trueprop")
    val coercion_function = statement(tp(eq(arr(bool, prop), trueprop_as_value, trueprop_as_value))).term
    check(coercion_function == app(app(core("eq", List(Arrow(Prop, Prop))),
      Abs(Prop, Bound(0, Prop))), Abs(Prop, Bound(0, Prop))), "partially applied Trueprop")
    check(article_names("and") == "Data.Bool./\\\\" &&
      article_names("or") == "Data.Bool.\\\\/" && article_names("choice") == "select",
      "OT-8 names retain OpenTheory name-component escaping")

    val description = description_definition(new Builder(_ => ()))
    val d = description.parameter
    val predicate = Arrow(d, Prop)
    val uniqueness = app(app(core("eq", List(Prop)), app(Bound(2, predicate), Bound(0, d))),
      app(app(core("eq", List(d)), Bound(0, d)), Bound(1, d)))
    check(description.body == Abs(predicate, app(core("choice", List(d)),
      Abs(d, app(core("forall", List(d)), Abs(d, uniqueness))))),
      "The is defined from choice of the unique element")

    // Source typing is checked before bool and prop collapse to one target type.
    refused(statement(Term.App(Term.Const("HOL.Trueprop"), Term.Const("Pure.all", List(bool)))))
    refused(statement(Term.App(Term.Const("HOL.Trueprop"), Term.OFCLASS(bool, "HOL.type"))))
    refused(statement(Term.Bound(0)))
    refused(statement(tp(Term.Const("unknown"))))
    refused(statement(tp(Term.Const("HOL.eq"))))
    refused(statement(tp(Term.Const("HOL.True", List(bool)))))
    refused(statement(tp(p)))
    refused(statement(tp(p), List("p" -> prop)))
    refused(statement(tp(p), List("p" -> bool, "p" -> bool)))
    refused(statement(tp(Term.Const("HOL.True")), types = List("'a" -> Nil, "'a" -> Nil)))
    refused(translator.typ(Term.Type("dummy")))
    refused(statement(Term.OFCLASS(bool, "Missing.class")))
    refused(statement(tp(Term.Const("Pure.dummy_pattern", List(bool)))))
    // Proof-only reconstruction must not leak into expected propositions or
    // headers. In particular, an elided Free type is not a hidden bool type.
    val dummy = Term.Type("dummy")
    val scope = new translator.Proof_Scope(
      Export_Theory.Prop(List("'a" -> List("Fields.field")), List("f" -> fty), tp(Term.Const("HOL.True"))),
      ty => Free(0, ty))
    val sorted = Term.TFree("'a", List("Fields.field"))
    val sorted_target = Type_Variable(Variable("'a"), List("Fields.field"))
    check(scope.body_type(sorted) == sorted_target, "hidden sorted types retain their requirements")
    check(scope.body_type(arr(dummy, dummy)) == Arrow(Prop, Prop), "erased unsorted types become bool")
    check(scope.body_expression(Term.Const("Pure.dummy_pattern", List(sorted))) ==
      app(core("choice", List(sorted_target)), Abs(sorted_target, core("true"))),
      "typed erased terms become closed selection terms")
    check(scope.body_expression(Term.Free("f", dummy)) == scope.parameter("f", fty),
      "restore function parameter types before hidden-type reconstruction")
    check(scope.body_expression(Term.Abs("x", dummy, Term.Bound(0))) == Abs(Prop, Bound(0, Prop)),
      "hidden lambda binder types are reconstructed uniformly")
    val first_bound = List(bool -> Free(101, Prop))
    val second_bound = List(bool -> Free(102, Prop))
    check(scope.body_expression(Term.Bound(0), first_bound) == first_bound.head._2,
      "proof expression opens its actual binder")
    check(scope.body_expression(Term.Bound(0), second_bound) == second_bound.head._2,
      "cached proof expressions distinguish binding environments")
    check(scope.body_expression(Term.Bound(0), first_bound) == first_bound.head._2,
      "cached proof expression preserves its original binder")
    refused(scope.expression(Term.Const("Pure.dummy_pattern", List(sorted))))
    refused(scope.expression(Term.Const("Pure.dummy_pattern", List(bool))))
    refused(scope.expression(Term.Abs("x", dummy, Term.Bound(0))))
    refused(scope.body_expression(Term.Free("missing", dummy)))
    refused(scope.body_expression(Term.Const("Pure.dummy_pattern")))
    refused(scope.body_expression(Term.Const("Pure.dummy_pattern", List(bool, bool))))
    refused(scope.body_expression(Term.Const("unknown", List(dummy))))
    refused(scope.body_type(Term.Type("dummy", List(bool))))
    refused(new translator.Proof_Scope(Export_Theory.Prop(Nil, List("x" -> dummy), tp(Term.Const("HOL.True"))),
      ty => Free(0, ty)))
    refused(statement(tp(Term.Var(Term.Indexname("x", -1), bool))))
    refused(statement(tp(eq(a, Term.Free("x", a), Term.Free("x", a))), List("x" -> a)))
    refused(new Translate.Translator(signature, max_nodes = 2).proposition(
      Export_Theory.Prop(Nil, List("p" -> bool), tp(p))))
    refused(new Translate.Translator(signature, max_depth = 2).proposition(
      Export_Theory.Prop(Nil, List("f" -> fty), tp(eq(fty, f, eta)))))
  }

  def main(args: Array[String]): Unit = Command_Line.tool {
    val options = Options.init() + "threads=4"
    val background = Sessions.background(options, "HOL")
    val session = using(Export.open_session_context(Store(options), background)) { context =>
      Export_Theory.read_session(context, session_stack = true)
    }
    unit(Translate.Signature.from_theories(session.theories))
    Output.writeln("Translation unit cases: passed")
  }
}
