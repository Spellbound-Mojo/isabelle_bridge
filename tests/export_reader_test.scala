package isabelle.isabelle_bridge

import isabelle._

/** Integration checks against the pinned Isabelle's own export databases. */
object Export_Reader_Test {
  private def require_test(ok: Boolean, message: String): Unit =
    if (!ok) error("Export reader test: " + message)

  private def class_premises(term: Term.Term): List[String] = term match {
    case Term.OFCLASS(_, name) => List(name)
    case Term.App(f, x) => class_premises(f) ::: class_premises(x)
    case Term.Abs(_, _, body) => class_premises(body)
    case _ => Nil
  }

  // Expected formulas come from Fields.thy, Transcendental.thy and NthRoot.thy
  // in the pinned release, not from serializing the reader's result.
  private def check_statements(theories: List[Export_Theory.Theory]): Unit = {
    import Term._
    val thms = theories.flatMap(_.thms).map(t => t.name -> t.the_content.prop).toMap
    def statement(name: String): Export_Theory.Prop =
      thms.getOrElse(name, error("Missing selected statement " + name))
    def unary(name: String, typ: Typ, x: Term): Term = App(Const(name, List(typ)), x)
    def binary(name: String, typ: Typ, x: Term, y: Term): Term =
      App(unary(name, typ, x), y)
    def equal(typ: Typ, x: Term, y: Term): Term =
      App(Const("HOL.Trueprop"), binary("HOL.eq", typ, x, y))
    def implies(x: Term, y: Term): Term = App(App(Const("Pure.imp"), x), y)
    def zero(typ: Typ): Term = Const("Groups.zero_class.zero", List(typ))
    def generic(prop: Export_Theory.Prop): Typ = {
      require_test(prop.typargs.size == 1 && prop.typargs.head._2.isEmpty,
        "generic type is unconstrained; class assumptions are explicit")
      TFree(prop.typargs.head._1)
    }

    val inverse = statement("Fields.division_ring_class.inverse_zero")
    val a = generic(inverse)
    require_test(inverse.args.isEmpty && inverse.term ==
      implies(OFCLASS(a, "Fields.division_ring"),
        equal(a, unary("Fields.inverse_class.inverse", a, zero(a)), zero(a))),
      "inverse_zero preserves the division_ring premise and inverse 0 = 0")

    val exp = statement("Transcendental.exp_add")
    val b = generic(exp)
    require_test(exp.args.size == 2 && exp.args.forall(_._2 == b), "exp_add variables")
    val x = Free(exp.args.head._1, b)
    val y = Free(exp.args(1)._1, b)
    def exponential(t: Term): Term = unary("Transcendental.exp", b, t)
    val exp_eq = equal(b, exponential(binary("Groups.plus_class.plus", b, x, y)),
      binary("Groups.times_class.times", b, exponential(x), exponential(y)))
    val exp_classes = List("Real_Vector_Spaces.banach", "Real_Vector_Spaces.real_normed_field")
    require_test(exp.term == exp_classes.foldRight(exp_eq)((c, t) => implies(OFCLASS(b, c), t)),
      "exp_add preserves both class premises and exp (x + y) = exp x * exp y")

    val real = Type("Real.real")
    val ln = statement("Transcendental.ln_0")
    require_test(ln.typargs.isEmpty && ln.args.isEmpty && ln.term ==
      equal(real, unary("Transcendental.ln_class.ln", real, zero(real)), zero(real)),
      "ln_0 is the real statement ln 0 = 0")

    val sqrt = statement("NthRoot.real_sqrt_minus")
    require_test(sqrt.typargs.isEmpty && sqrt.args.size == 1 && sqrt.args.head._2 == real,
      "real_sqrt_minus has one real variable")
    val r = Free(sqrt.args.head._1, real)
    def minus(t: Term): Term = unary("Groups.uminus_class.uminus", real, t)
    def root(t: Term): Term = App(Const("NthRoot.sqrt"), t)
    require_test(sqrt.term == equal(real, root(minus(r)), minus(root(r))),
      "real_sqrt_minus preserves the odd real square root")
  }

  def main(args: Array[String]): Unit = Command_Line.tool {
    val options = Options.init() + "threads=4"
    val fixtures = List(Bridge_Tool.home + Path.explode("tests/fixtures"))
    val progress = new Console_Progress()
    args.toList match {
      case List("missing") =>
        val failed = Exn.capture {
          Export_Reader.read(options, "Bridge_Reader_Test", dirs = fixtures)
        }
        failed match {
          case Exn.Exn(exn) => require_test(Exn.message(exn).contains("export_theory"),
            "missing content must explain the rebuild")
          case _ => error("ordinary build must be refused")
        }

      case List("build") =>
        Export_Reader.build(options, List("Bridge_Reader_Test"), dirs = fixtures, progress = progress)

      case List("fixture") =>
        val result = Export_Reader.read(options, "Bridge_Reader_Test", dirs = fixtures)
        val theories = result.session.theories
        require_test(theories.map(_.name) == List("Bridge_Reader_Test.Reader_Fixture"),
          "session excludes imported HOL and Pure theories")
        val thy = theories.head
        require_test(thy.types.nonEmpty && thy.consts.nonEmpty && thy.axioms.nonEmpty &&
          thy.constdefs.nonEmpty && thy.typedefs.nonEmpty, "declarations and definitions retained")
        require_test(thy.classes.size == 2 && thy.classrel.nonEmpty && thy.arities.nonEmpty,
          "classes, relations and instances retained")
        val refl = thy.thms.find(_.name.endsWith(".sorted_refl")).get.the_content
        require_test(class_premises(refl.prop.term).exists(_.endsWith(".bridge_pointed")),
          "explicit class premise retained")
        val marker = thy.thms.find(_.name.endsWith(".marker_true")).get
        require_test(marker.the_content.deps.nonEmpty, "theorem dependencies retained")
        require_test(marker.pos.nonEmpty, "theorem source position retained")
        val reread = Export_Reader.read(options, "Bridge_Reader_Test", dirs = fixtures)
        require_test(result.session.theories == reread.session.theories,
          "reading existing exports is deterministic")

      case List("HOL") =>
        val result = Export_Reader.read(options, "HOL", progress = progress)
        val theories = result.session.theories
        require_test(theories.map(_.thms.size).sum == 33673, "HOL theorem count")
        require_test(theories.map(_.classes.size).sum == 242, "HOL class count")
        require_test(theories.map(_.arities.size).sum == 1831, "HOL arity count")
        for (name <- List("inverse_zero", "exp_add", "ln_0", "real_sqrt_minus")) {
          val selected = theories.flatMap(_.thms).filter(_.name.endsWith("." + name))
          require_test(selected.nonEmpty, "selected theorem " + name)
          selected.foreach(thm => progress.echo(thm.name + ": " + thm.the_content.prop))
        }
        check_statements(theories)
        Export_Reader.write_measurements(result, Bridge_Tool.home + Path.explode("build/hol-reader.json"))

      case _ => error("Expected missing, build, fixture or HOL")
    }
    progress.echo("Export reader " + args.mkString(" ") + ": passed")
  }
}
