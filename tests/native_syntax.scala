package isabelle.isabelle_bridge

import isabelle._

/** Test-only serialization of native syntax; performs no translation. */
object Native_Syntax {
  def typ(t: Term.Typ): Any = t match {
    case Term.Type(n, a) => List("type", n, a.map(typ))
    case Term.TFree(n, s) => List("free", n, null, s)
    case Term.TVar(n, s) => List("schematic", n.name, n.index, s)
  }
  def term(t: Term.Term): Any = t match {
    case Term.Const(n, ts) => List("const", n, ts.map(typ))
    case Term.Free(n, ty) => List("free", n, typ(ty))
    case Term.Var(n, ty) => List("schematic", n.name, n.index, typ(ty))
    case Term.Bound(i) => List("bound", i)
    case Term.Abs(n, ty, b) => List("abs", n, typ(ty), term(b))
    case Term.App(f, x) => List("app", term(f), term(x))
    case Term.OFCLASS(ty, c) => List("ofclass", typ(ty), c)
  }

  def prop(p: Export_Theory.Prop): Any = JSON.Object(
    "types" -> p.typargs.map { case (n, s) => typ(Term.TFree(n, s)) }, "term" -> term(p.term))
}
