package isabelle.isabelle_bridge

import isabelle._

/** Native data only: citations and oracle occurrences still require the I3.2
  * derivation audit and translation. Nothing here is a checked store proof.
  */
private[isabelle_bridge] object Proof_Reader {
  case class Source(owner: String, theory: String, name: String,
    serial: Long, position: Position.T, export_session: String) {
    def id: Export_Theory.Thm_Id = Export_Theory.Thm_Id(serial, theory)
  }
  case class Limits(max_boxes: Int = 100000, max_nodes: Long = 10000000) {
    require(max_boxes > 0 && max_nodes > 0)
  }
  case class Theorem(source: Source, statement: Export_Theory.Thm,
    boxes: List[(Export_Theory.Thm_Id, Export_Theory.Proof)],
    citations: List[Source], oracles: List[String], constructors: Map[String, Long])
  case class Measurement(theory: String, theorems: Int, boxes: Long, citations: Long,
    oracle_roots: List[String], constructors: Map[String, Long], seconds: Double) {
    def json: JSON.T = JSON.Object("release" -> Isabelle_System.getenv("ISABELLE_NAME"),
      "theory" -> theory, "theorems" -> theorems, "boxes_per_root_total" -> boxes,
      "citations_per_root_total" -> citations, "roots_with_direct_oracles" -> oracle_roots,
      "constructors" -> constructors, "read_seconds" -> seconds)
  }

  class Reader(context: Export.Session_Context) {
    // Only metadata is retained across theories. Native proof bodies are released
    // after each callback; Term.Cache.none prevents session-wide proof interning.
    private val named: Map[Export_Theory.Thm_Id, Source] =
      Export_Theory.theory_names(context, session_stack = true).flatMap { theory =>
        val export_session = context(theory, Export.THEORY_PREFIX + "parents").session_name
        val owner = context.sessions_structure.theory_qualifier(theory)
        Export_Theory.read_thms(context.theory(theory, Some(Term.Cache.none))).map { t =>
          val source = Source(owner, theory, t.name, t.serial, t.pos, export_session)
          source.id -> source
        }
      }.toMap

    def expand(source: Source, statement: Export_Theory.Thm, limits: Limits,
      already_inspected: Export_Theory.Thm_Id => Boolean = _ => false): Theorem = {
      var citations = Map.empty[Export_Theory.Thm_Id, Source]
      var requested = 0
      val boxes = try { Export_Theory.read_proof_boxes(context, statement.proof,
        suppress = id => {
          named.get(id) match {
            case Some(citation) if id != source.id =>
              citations += id -> citation
              true
            case _ if already_inspected(id) => true
            case _ =>
              requested += 1
              if (requested > limits.max_boxes)
                error("Proof box limit exceeded for " + source.name)
              false
          }
        }, other_cache = Some(Term.Cache.none)) }
      catch { case _: XML.XML_Body =>
        error("Cannot decode recorded proof for " + source.name + " in " + source.theory +
          " with the pinned Isabelle decoder (malformed or unsupported proof data)")
      }

      var constructors = Map.empty[String, Long]
      var oracles = Set.empty[String]
      var nodes = 0L
      // Iterative traversal avoids consuming the JVM stack for inspection.
      var pending = statement.proof :: boxes.map(_._2.proof)
      while (pending.nonEmpty) {
        val proof = pending.head
        pending = pending.tail
        nodes += 1
        if (nodes > limits.max_nodes) error("Proof node limit exceeded for " + source.name)
        val kind = proof match {
          case Term.MinProof => error("Missing recorded proof for " + source.name +
            "; rebuild this theory with record_proofs=2, export_proofs=true and export_theory=true")
          case Term.Abst(_, _, p) => pending ::= p; "Abst"
          case Term.AbsP(_, _, p) => pending ::= p; "AbsP"
          case Term.Appt(p, _) => pending ::= p; "Appt"
          case Term.AppP(p, q) => pending = p :: q :: pending; "AppP"
          case Term.PBound(_) => "PBound"
          case Term.Hyp(_) => "Hyp"
          case Term.PAxm(_, _) => "PAxm"
          case Term.PClass(_, _) => "PClass"
          case Term.Oracle(name, _, _) => oracles += name; "Oracle"
          case Term.PThm(_, _, _, _) => "PThm"
        }
        constructors += kind -> (constructors.getOrElse(kind, 0L) + 1)
      }
      Theorem(source, statement, boxes,
        citations.values.toList.sortBy(s => (s.theory, s.name, s.serial)),
        oracles.toList.sorted, constructors)
    }

    def read(theory: String, limits: Limits = Limits(), selected: Option[Set[String]] = None,
      already_inspected: Export_Theory.Thm_Id => Boolean = _ => false)
      (consume: Theorem => Unit): Measurement = {
      val start = System.nanoTime()
      val thms = Export_Theory.read_thms(context.theory(theory, Some(Term.Cache.none)))
      if (thms.isEmpty) error("No theorem exports for " + theory)
      var boxes = 0L
      var citations = 0L
      var oracle_roots = List.empty[String]
      var constructors = Map.empty[String, Long]
      val accepted = thms.filter(t => selected.forall(_(t.name)))
      if (selected.exists(s => !s.subsetOf(thms.map(_.name).toSet)))
        error("Selected proof theorem is absent from " + theory)
      for (thm <- accepted) {
        val id = Export_Theory.Thm_Id(thm.serial, theory)
        val source = named.getOrElse(id, error("Missing theorem identity " + id))
        val result = expand(source, thm.the_content, limits, already_inspected)
        consume(result)
        boxes += result.boxes.size
        citations += result.citations.size
        if (result.oracles.nonEmpty) oracle_roots ::= thm.name
        for ((kind, count) <- result.constructors)
          constructors += kind -> (constructors.getOrElse(kind, 0L) + count)
      }
      Measurement(theory, accepted.size, boxes, citations, oracle_roots.reverse,
        constructors, (System.nanoTime() - start) / 1e9)
    }
  }
}
