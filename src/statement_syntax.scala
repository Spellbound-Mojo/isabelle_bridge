package isabelle.isabelle_bridge

/** Private target syntax, not an article format and not a checked kernel term. */
private[isabelle_bridge] object Statement_Syntax {
  case class Variable(name: String, index: Option[Int] = None)
  sealed trait Typ
  case object Prop extends Typ
  case class Arrow(domain: Typ, range: Typ) extends Typ
  case class Itself(argument: Typ) extends Typ
  case class Type_Constant(name: String, arguments: List[Typ]) extends Typ
  case class Type_Variable(variable: Variable, sort: List[String]) extends Typ

  sealed trait Symbol
  case class Core(name: String) extends Symbol
  case class Imported(name: String) extends Symbol
  case class Class_Predicate(name: String) extends Symbol
  case object Description extends Symbol

  sealed trait Expr { def typ: Typ }
  case class Constant(symbol: Symbol, arguments: List[Typ], typ: Typ) extends Expr
  case class Free(id: Int, typ: Typ) extends Expr
  case class Bound(index: Int, typ: Typ) extends Expr
  case class Abs(domain: Typ, body: Expr) extends Expr {
    def typ: Typ = Arrow(domain, body.typ)
  }
  case class App(function: Expr, argument: Expr, typ: Typ) extends Expr
  case class Formula(types: List[Type_Variable], term: Expr)
  case class Definition(symbol: Symbol, parameter: Type_Variable, body: Expr)
  case class Source(prover: String, release: String, session: String, theory: String,
    theorem: String, position: isabelle.Position.T)
  case class Statement(source: Source, formula: Formula, dependencies: List[isabelle.Thm_Name],
    definitions: List[Definition])

  // Standard OpenTheory boolean, equality, and choice symbol names, including
  // name-component escaping of /\ and \/.
  val article_names: Map[String, String] = Map(
    "eq" -> "=", "choice" -> "select", "true" -> "Data.Bool.T",
    "false" -> "Data.Bool.F", "forall" -> "Data.Bool.!", "exists" -> "Data.Bool.?",
    "unique" -> "Data.Bool.?!", "and" -> "Data.Bool./\\\\", "or" -> "Data.Bool.\\\\/",
    "imp" -> "Data.Bool.==>", "not" -> "Data.Bool.~", "if" -> "Data.Bool.cond")

  def core(name: String, arguments: List[Typ] = Nil): Constant = {
    def mono(t: Typ): Typ = { require(arguments.isEmpty); t }
    def poly(f: Typ => Typ): Typ = { require(arguments.size == 1); f(arguments.head) }
    val typ = name match {
      case "true" | "false" => mono(Prop)
      case "not" => mono(Arrow(Prop, Prop))
      case "and" | "or" | "imp" => mono(Arrow(Prop, Arrow(Prop, Prop)))
      case "eq" => poly(a => Arrow(a, Arrow(a, Prop)))
      case "forall" | "exists" | "unique" => poly(a => Arrow(Arrow(a, Prop), Prop))
      case "choice" => poly(a => Arrow(Arrow(a, Prop), a))
      case "if" => poly(a => Arrow(Prop, Arrow(a, Arrow(a, a))))
      case "type" => poly(Itself.apply)
      case _ => throw new IllegalArgumentException("Unknown core constant " + name)
    }
    Constant(Core(name), arguments, typ)
  }

  def class_predicate(name: String, typ: Typ): Constant =
    Constant(Class_Predicate(name), List(typ), Arrow(Itself(typ), Prop))

  /** All construction and substitution shares the caller's work/depth budget. */
  class Builder(spend: Int => Unit) {
    def shift(t: Expr, amount: Int, cutoff: Int = 0, depth: Int = 0): Expr = {
      spend(depth)
      t match {
        case Bound(i, ty) if i >= cutoff => Bound(i + amount, ty)
        case Abs(ty, b) => Abs(ty, shift(b, amount, cutoff + 1, depth + 1))
        case App(f, x, ty) => App(shift(f, amount, cutoff, depth + 1),
          shift(x, amount, cutoff, depth + 1), ty)
        case _ => t
      }
    }

    private def substitute(t: Expr, argument: Expr, level: Int = 0, depth: Int = 0): Expr = {
      spend(depth)
      t match {
        case Bound(i, _) if i == level => shift(argument, level)
        case Bound(i, ty) if i > level => Bound(i - 1, ty)
        case Abs(ty, b) => Abs(ty, substitute(b, argument, level + 1, depth + 1))
        case App(f, x, _) => apply(substitute(f, argument, level, depth + 1),
          substitute(x, argument, level, depth + 1), depth + 1)
        case _ => t
      }
    }

    def apply(f: Expr, x: Expr, depth: Int = 0): Expr = {
      spend(depth)
      f.typ match {
        case Arrow(domain, range) if domain == x.typ => f match {
          case Abs(_, body) => substitute(body, x, depth = depth + 1)
          case _ => App(f, x, range)
        }
        case _ => throw new IllegalArgumentException("Ill-typed target application")
      }
    }

    def abstract_free(t: Expr, variable: Free, level: Int = 0, depth: Int = 0): Expr = {
      spend(depth)
      t match {
        case Free(id, ty) if id == variable.id => Bound(level, ty)
        case Bound(i, ty) if i >= level => Bound(i + 1, ty)
        case Abs(ty, body) => Abs(ty, abstract_free(body, variable, level + 1, depth + 1))
        case App(f, x, ty) => App(abstract_free(f, variable, level, depth + 1),
          abstract_free(x, variable, level, depth + 1), ty)
        case _ => t
      }
    }
  }

  // Small hand-written expected formulas in tests use this convenience builder.
  def app(f: Expr, x: Expr): Expr = new Builder(_ => ()).apply(f, x)

  /** Definite description selects the unique element, when one exists.
    * The singleton law follows from choice; no axiom for The is introduced.
    */
  def description_definition(builder: Builder): Definition = {
    val a = Type_Variable(Variable("'description"), Nil)
    val predicate = Arrow(a, Prop)
    // λP. select (λx. ∀y. P y = (y = x))
    val py = builder.apply(Bound(2, predicate), Bound(0, a))
    val yx = builder.apply(builder.apply(core("eq", List(a)), Bound(0, a)), Bound(1, a))
    val iff = builder.apply(builder.apply(core("eq", List(Prop)), py), yx)
    val every = builder.apply(core("forall", List(a)), Abs(a, iff))
    val chosen = builder.apply(core("choice", List(a)), Abs(a, every))
    Definition(Description, a, Abs(predicate, chosen))
  }
}
