package isabelle.isabelle_bridge

import isabelle._

/** Additional native metadata, tied to the exact exported theorem identity and
  * normalized proposition. Never interpret missing data as an empty oracle set. */
private[isabelle_bridge] object Derivation_Audit {
  case class Theorem(serial: Long, digest: String, oracles: List[String])
  case class Witness(type_name: String, axiom_digest: String, prop: Export_Theory.Prop,
    concrete: Export_Theory.Prop, oracles: List[String], dependencies: List[String])
  case class Sort_Key(kind: String, name: String, domain: List[Term.Sort], target: String)
  case class Sort_Witness(native_digest: String, prop: Export_Theory.Prop,
    oracles: List[String], dependencies: List[String])
  case class Theory(theorems: Map[String, Theorem], witnesses: Map[String, Witness],
    sorts: Map[Sort_Key, Sort_Witness])
  case class Result(release: String, theories: Map[String, Theory]) {
    def validate(theory: Export_Theory.Theory): Theory = {
      if (release != Isabelle_System.getenv("ISABELLE_NAME")) error("Audit release mismatch")
      val audit = theories.getOrElse(theory.name, error("Missing derivation audit: " + theory.name))
      if (audit.theorems.keySet != theory.thms.map(_.name).toSet)
        error("Incomplete theorem audit: " + theory.name)
      for (thm <- theory.thms) {
        val row = audit.theorems(thm.name)
        if (row.serial != thm.serial || row.digest != digest(thm.the_content.prop))
          error("Stale theorem audit: " + thm.name)
      }
      for (td <- theory.typedefs) {
        val witness = audit.witnesses.getOrElse(td.axiom_name,
          error("Missing typedef witness: " + td.axiom_name))
        if (witness.type_name != td.name) error("Typedef witness identity mismatch: " + td.name)
        val axiom = theory.axioms.find(_.name == td.axiom_name).getOrElse(
          error("Missing typedef axiom: " + td.axiom_name))
        if (witness.axiom_digest != digest(axiom.the_content.prop))
          error("Stale typedef audit: " + td.axiom_name)
      }
      val expected = theory.classrel.map(r =>
        Sort_Key("classrel", r.class1, Nil, r.class2) -> r.prop) :::
        theory.arities.map(a => Sort_Key("arity", a.type_name, a.domain, a.codomain) -> a.prop)
      if (audit.sorts.keySet != expected.map(_._1).toSet)
        error("Incomplete sort witness audit: " + theory.name)
      for ((key, prop) <- expected if audit.sorts(key).native_digest != digest(prop))
        error("Stale sort witness audit: " + theory.name + ": " + key)
      audit
    }
  }

  private def unique[A](rows: List[(String, A)]): Map[String, A] = {
    if (rows.map(_._1).distinct.size != rows.size) error("Duplicate derivation audit entry")
    rows.toMap
  }

  def digest(prop: Export_Theory.Prop): String = {
    import XML.Encode._
    import Term_XML.Encode._
    SHA1.digest(YXML.string_of_body(triple(list(pair(string, sort)),
      list(pair(string, typ)), term)((prop.typargs, prop.args, prop.term)))).toString
  }

  def read(path: Path): Result = {
    import XML.Decode._
    val thms = list(pair(string, pair(long, pair(string, list(string)))))
    val witness = list(pair(string, pair(string, pair(string,
      pair(Export_Theory.decode_prop, pair(Export_Theory.decode_prop,
        pair(list(string), list(string))))))))
    val key = pair(string, pair(string, pair(list(Term_XML.Decode.sort), string)))
    val sorts = list(pair(key, pair(string,
      pair(Export_Theory.decode_prop, pair(list(string), list(string))))))
    val (version, release, rows) = triple(int, string, list(pair(string, triple(thms, witness, sorts))))(
      YXML.parse_body(YXML.Source(File.read(path))))
    if (version != 2) error("Unsupported derivation audit cache version")
    Result(release, unique(rows.map { case (name, (ts, ws, ss)) =>
      val sort_rows = ss.map { case ((kind, (symbol, (domain, target))), (hash, (prop, (oracles, deps)))) =>
        Sort_Key(kind, symbol, domain, target) -> Sort_Witness(hash, prop, oracles, deps) }
      if (sort_rows.map(_._1).distinct.size != sort_rows.size) error("Duplicate sort witness audit")
      name -> Theory(unique(ts.map { case (n, (serial, (hash, oracles))) =>
        n -> Theorem(serial, hash, oracles) }),
        unique(ws.map { case (n, (typ, (hash, (prop, (concrete, (oracles, deps)))))) =>
          n -> Witness(typ, hash, prop, concrete, oracles, deps) }), sort_rows.toMap)
    }))
  }
}
