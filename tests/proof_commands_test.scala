package isabelle.isabelle_bridge

import isabelle._

/** Expected sequents use only the primitive HOL meanings, independently of
  * the Isabelle proof decoder.
  */
object Proof_Commands_Test {
  import Statement_Syntax._
  def main(args: Array[String]): Unit = Command_Line.tool {
    val writer = new Article_Writer.Writer(3)
    val logic = new Proof_Commands.Logic(writer)
    val p = Free(0, Prop)
    val q = Free(1, Prop)
    val a = Type_Variable(Variable("'a"), Nil)
    val x = Free(2, a)
    def publish(proof: logic.Proof, expected: Expr): Unit = {
      assert(proof.conclusion == expected && proof.hypotheses.isEmpty)
      logic.publish(proof)
    }
    val identity = logic.forall_intro(p, logic.imp_intro(p, logic.assume(p)))
    publish(identity, app(core("forall", List(Prop)),
      Abs(Prop, app(app(core("imp"), Bound(0, Prop)), Bound(0, Prop)))))
    val reflexive = logic.forall_intro(x, logic.refl(x))
    publish(reflexive, app(core("forall", List(a)),
      Abs(a, app(app(core("eq", List(a)), Bound(0, a)), Bound(0, a)))))
    val conjunction = logic.and_intro(logic.truth, logic.truth)
    publish(conjunction, app(app(core("and"), core("true")), core("true")))
    val implication = logic.imp_intro(p, logic.imp_intro(q,
      logic.and_intro(logic.assume(p), logic.assume(q))))
    val specialized = logic.forall_elim(logic.forall_elim(
      logic.forall_intro(p, logic.forall_intro(q, implication)), core("true")), core("true"))
    publish(logic.imp_elim(logic.imp_elim(specialized, logic.truth), logic.truth),
      conjunction.conclusion)
    publish(logic.forall_elim(identity, core("true")),
      app(app(core("imp"), core("true")), core("true")))
    val captured = logic.forall_intro(p, logic.forall_intro(q,
      logic.imp_intro(p, logic.assume(p))))
    publish(captured, app(core("forall", List(Prop)), Abs(Prop,
      app(core("forall", List(Prop)), Abs(Prop,
        app(app(core("imp"), Bound(1, Prop)), Bound(1, Prop)))))))
    val f = Free(3, Arrow(a, a))
    val eta = logic.eq(Abs(a, App(f, Bound(0, a), a)), f)
    publish(logic.forall_intro(f, logic.fit(logic.refl(f), eta)), logic.all(f, eta))
    val identity_a = Abs(a, Bound(0, a))
    val redex = App(Abs(Arrow(a, a), App(Bound(0, Arrow(a, a)),
      App(Bound(0, Arrow(a, a)), x, a), a)), identity_a, a)
    publish(logic.forall_intro(x, logic.normalize(logic.beta(redex))),
      logic.all(x, logic.eq(x, x)))
    val predicate = Free(4, Arrow(a, Prop))
    val universal = app(core("forall", List(a)), predicate)
    val elimination = logic.imp_intro(universal, logic.forall_elim(logic.assume(universal), x))
    publish(logic.forall_intro(predicate, logic.forall_intro(x, elimination)),
      logic.all(predicate, logic.all(x, logic.imp(universal, app(predicate, x)))))
    publish(logic.forall_intro(f, logic.forall_elim(logic.forall_intro(f, logic.refl(f)), f)),
      logic.all(f, logic.eq(f, f)))
    def refused(body: => Unit): Unit = assert(Exn.capture(body).isInstanceOf[Exn.Exn[_]])
    refused { logic.forall_intro(p, logic.assume(p)); () }
    refused { logic.imp_elim(identity, logic.truth); () }
    refused { logic.eq_mp(logic.refl(core("false")), logic.truth); () }
    refused { logic.forall_elim(identity, x); () }
    val dir = Bridge_Tool.home + Path.explode("build/proof-commands")
    Isabelle_System.make_directory(dir)
    File.write(dir + Path.basic("logic.art"), writer.result)
    println("Proof commands: ten expected sequents, explicit beta/eta and four side-condition refusals passed")
  }
}
