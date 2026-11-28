package isabelle.isabelle_bridge

import isabelle._

/** Native evidence for the I1.4/I2 gap: superclass edges can arrive later. */
object Class_Relation_Audit {
  def main(args: Array[String]): Unit = Command_Line.tool {
    val background = Sessions.background(Options.init(), "HOL").check_errors
    val native = using(Export.open_session_context(Store(Options.init()), background)) {
      context => Export_Theory.read_session(context, session_stack = true)
    }
    val owners = native.theories.flatMap(t => t.classes.map(_.name -> t.name)).toMap
    val audit = Derivation_Audit.read(Bridge_Tool.home + Path.explode("build/audit-HOL.yxml"))
    var witnesses = 0
    var arities = 0
    for (theory <- native.theories) {
      val checked = audit.validate(theory)
      for (relation <- theory.classrel) {
        val key = Derivation_Audit.Sort_Key("classrel", relation.class1, Nil, relation.class2)
        val witness = checked.sorts(key)
        if (witness.oracles.nonEmpty) error("Oracle in native class-relation witness: " + key)
        val exact = witness.prop.term match {
          case Term.App(Term.App(Term.Const("Pure.imp", Nil), Term.OFCLASS(a, sub)), Term.OFCLASS(b, sup)) =>
            a == b && sub == relation.class1 && sup == relation.class2 &&
              (a match { case Term.TFree(_, Nil) => true; case _ => false })
          case _ => false
        }
        if (!exact || witness.prop.typargs.size != 1 || witness.prop.typargs.head._2.nonEmpty ||
            witness.prop.args.nonEmpty) error("Malformed native class-relation witness: " + key)
        witnesses += 1
      }
      for (arity <- theory.arities) {
        val key = Derivation_Audit.Sort_Key("arity", arity.type_name, arity.domain, arity.codomain)
        val witness = checked.sorts(key)
        if (witness.oracles.nonEmpty || witness.prop != arity.prop)
          error("Invalid native arity witness: " + key)
        arities += 1
      }
      if (theory.classrel.nonEmpty) {
        val r = theory.classrel.head
        val key = Derivation_Audit.Sort_Key("classrel", r.class1, Nil, r.class2)
        val missing = audit.copy(theories = audit.theories.updated(theory.name,
          checked.copy(sorts = checked.sorts - key)))
        if (Exn.capture(missing.validate(theory)).isInstanceOf[Exn.Res[?]])
          error("Missing relation witness was accepted")
      }
    }
    var scopes = Map.empty[String, Set[String]]
    for (t <- native.theories) scopes += t.name -> (Set(t.name) ++ t.parents.flatMap(scopes))
    val rows = native.theories.flatMap(t => t.classrel.filter(r =>
      !scopes(owners(r.class1))(owners(r.class2))).map(r =>
      (t.name, r.class1, owners(r.class1), r.class2, owners(r.class2))))
    if (rows.size != 186 || !rows.contains(("HOL.Rings", "Groups.comm_monoid_mult",
      "HOL.Groups", "Rings.dvd", "HOL.Rings")))
      error("Pinned HOL late class-relation regression")
    val report = JSON.Object("release" -> "Isabelle2025-2", "session" -> "HOL",
      "late_relation_rows" -> rows.size,
      "checked_class_witnesses" -> witnesses, "checked_arity_witnesses" -> arities,
      "relations" -> rows.map { case (at, sub, sub_owner, sup, sup_owner) =>
        JSON.Object("introduced_in" -> at, "subclass" -> sub, "subclass_theory" -> sub_owner,
          "superclass" -> sup, "superclass_theory" -> sup_owner)
      })
    File.write(Bridge_Tool.home + Path.explode("build/class-relations-HOL.json"),
      JSON.Format(report) + "\n")
    if (witnesses != 5309 || arities != 1831) error("Pinned sort witness inventory changed")
    Output.writeln("Class-relation audit: " + witnesses + " checked implications, " + arities +
      " checked arities; 186 late relation rows")
  }
}
