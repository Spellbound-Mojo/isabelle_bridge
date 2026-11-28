package isabelle.isabelle_bridge

import isabelle._
import scala.collection.mutable

private[isabelle_bridge] object Proof_Articles {
  def write(native: Export_Theory.Session, plan: Definition_Plan.Result,
    audit: Derivation_Audit.Result, selected: Set[String], output: Path,
    context: Export.Session_Context, signature: Translate.Signature,
    share: Boolean = true, progress: Progress = new Progress): List[Statement_Articles.Measurement] = {
    native.theories.foreach(audit.validate)
    val eligible = plan.theories.flatMap(t => t.accepted.map(e =>
      Export_Theory.Thm_Id(e.serial, t.name) -> e.the_content.prop)).toMap
    val definitions = plan.nodes.values.flatMap(n => n.equation.map(e => e.definition.axiom_name -> n.id) ++
      n.type_definition.map(d => d.axiom_name -> n.id)).toMap
    val axioms = native.theories.flatMap(_.axioms.map(a => a.name -> a.the_content.prop)).toMap
    val parts = plan.nodes.values.flatMap(n => n.type_definition.toList.flatMap(d =>
      List("constant:" + d.abs_name, "constant:" + d.rep_name).map(_ -> n.id))).toMap
    val reader = new Proof_Reader.Reader(context)
    val required = mutable.Map.empty[String, Set[String]]
    // Two streamed passes keep proof-only declarations ahead of their uses
    // without retaining a theory's expanded anonymous bodies in memory.
    for (theory <- plan.theories if selected(theory.name)) {
      val refs = mutable.Set.empty[String]
      def proof_refs(ids: Iterable[String]): Unit =
        refs ++= ids.filterNot(id => id == "type:dummy" || id == "constant:Pure.dummy_pattern")
      def term(t: Term.Term): Unit =
        proof_refs(Definition_Plan.prop_refs(Export_Theory.Prop(Nil, Nil, t)))
      var preflight_count = 0
      // Dependency collection takes a union across roots. A box already
      // inspected in this pass contributes the same declarations/citations.
      // Only identities are retained; translation still reads complete roots.
      val inspected = mutable.Set.empty[Export_Theory.Thm_Id]
      reader.read(theory.name, selected = Some(theory.accepted.map(_.name).toSet),
        already_inspected = inspected) { root =>
        preflight_count += 1
        progress.echo("Proof dependencies " + preflight_count + "/" + theory.accepted.size + ": " + root.source.name)
        if (root.oracles.nonEmpty) error("Oracle in proof: " + root.source.name)
        for (c <- root.citations) {
          val prop = eligible.getOrElse(c.id, error("Excluded or unaudited citation: " + c.name))
          refs ++= Definition_Plan.prop_refs(prop)
        }
        refs ++= Definition_Plan.prop_refs(root.statement.prop)
        root.boxes.foreach { case (id, b) =>
          inspected += id
          refs ++= Definition_Plan.prop_refs(Export_Theory.Prop(b.typargs, b.args, b.term))
        }
        var pending = root.statement.proof :: root.boxes.map(_._2.proof)
        while (pending.nonEmpty) {
          val p = pending.head; pending = pending.tail
          p match {
            case Term.Abst(_, ty, q) => proof_refs(Definition_Plan.type_refs(ty)); pending ::= q
            case Term.AbsP(_, h, q) => term(h); pending ::= q
            case Term.Appt(q, x) => term(x); pending ::= q
            case Term.AppP(q, r) => pending = q :: r :: pending
            case Term.Hyp(h) => term(h)
            case Term.PAxm(name, ts) =>
              proof_refs(ts.flatMap(Definition_Plan.type_refs))
              refs ++= Definition_Plan.prop_refs(axioms.getOrElse(name, error("Unknown axiom: " + name)))
              definitions.get(name).foreach(refs += _)
            case Term.PThm(_, _, _, ts) => proof_refs(ts.flatMap(Definition_Plan.type_refs))
            case Term.PClass(ty, cls) => proof_refs(Definition_Plan.type_refs(ty)); refs += "class:" + cls
            case Term.PBound(_) => ()
            case _ => error("Unrecorded or unsafe native proof")
          }
        }
      }
      required(theory.name) = refs.map(id => parts.getOrElse(id, id)).toSet
    }
    Statement_Articles.write(native, plan, audit, selected, output,
      Some(Statement_Articles.Proofs(required.toMap, (theory, writer) => {
        val translator = new Proof_Translate.Translator(native, plan, audit, writer)
        val names = plan.theories.find(_.name == theory).get.accepted.map(_.name).toSet
        var written = 0
        reader.read(theory, selected = Some(names)) { root =>
          progress.echo("Proof translation " + (written + 1) + "/" + names.size + ": " + root.source.name)
          translator.write(root)
          written += 1
        }
        translator.sources
      }, share = share)), signature = Some(signature))
  }
}
