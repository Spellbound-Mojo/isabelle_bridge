package isabelle.isabelle_bridge

import isabelle._

/** I1.3 gates and hostile metadata checks. Expected exclusions come from
  * Isabelle's oracle inspection and the AFP entry's explicit axiomatizations. */
object Definition_Test {
  private def check(ok: Boolean, message: String): Unit =
    if (!ok) error("Definition test: " + message)

  private def refused(message: String)(body: => Unit): Unit =
    Exn.capture(body) match {
      case Exn.Exn(_) => ()
      case _ => error("Definition test: expected refusal of " + message)
    }

  def main(args: Array[String]): Unit = Command_Line.tool {
    val session = args(0)
    val options = Options.init() + "threads=4"
    val dirs = List(Bridge_Tool.home + Path.explode("tests/fixtures"),
      Bridge_Tool.home + Path.explode(".cache/afp-2025-2/thys/AnselmGod"))
    val background = Sessions.background(options, session, dirs = dirs).check_errors
    using(Export.open_session_context(Store(options), background)) { context =>
      val start = System.nanoTime()
      val native = Export_Theory.read_session(context, session_stack = true)
      val read_seconds = (System.nanoTime() - start) / 1e9
      val audit = Derivation_Audit.read(Bridge_Tool.home + Path.explode("build/audit-" + session + ".yxml"))
      val owners = Export_Reader.owners(native, context)
      val result = Definition_Plan.build(native, audit, owners)
      val own = Export_Theory.theory_names(context).toSet
      val reports = result.theories.filter(t => own(t.name))
      result.write_report(Bridge_Tool.home + Path.explode("build/definitions-" + session + ".json"),
        own, read_seconds)

      for (theory <- reports) {
        val positions = theory.definitions.map(_.id).zipWithIndex.toMap
        for ((node, i) <- theory.definitions.zipWithIndex; dep <- node.dependencies)
          check(positions.get(dep).exists(_ < i), "dependency precedes " + node.id)
        for (node <- theory.definitions; cls <- node.class_declaration; (parameter, _) <- cls.params)
          check(node.dependencies("constant:" + parameter), "class parameter is an explicit declaration dependency")
        check(theory.definitions.forall(_.witness.forall(_.oracles.isEmpty)),
          "safe articles cannot retain unsafe typedef witnesses")
      }

      session match {
        case "HOL" =>
          val exclusions = reports.flatMap(_.excluded)
          val expected = Library.trim_split_lines(File.read(
            Bridge_Tool.home + Path.explode("tests/hol_oracle_theorems.txt"))).toSet
          check(exclusions.map(_.source.theorem).toSet == expected && exclusions.size == 32,
            "exact 32 HOL exclusions")
          check(exclusions.forall(_.oracles == List("Pure.skip_proof")), "HOL oracle identities")
          check(reports.forall(_.unsupported_axioms.isEmpty), "HOL has no unsupported axioms")
          check(reports.map(_.accepted.size).sum == 33673 - 32, "eligible HOL statements")
          check(result.nodes.values.count(_.kind == "type_definition") == 77, "77 type definitions")
          check(result.nodes.values.count(_.kind == "foundation") == 22, "15 HOL and 7 Pure foundations")
          check(result.nodes.values.filter(_.kind == "type_definition").forall(_.witness.isDefined),
            "all typedef witnesses retained")
          check(result.nodes("type:Nat.nat").witness.get.concrete.typargs.isEmpty,
            "the monomorphic nat witness has no unused proof-only type parameters")
          check(result.nodes("constant:HOL.The").description_definition.isDefined,
            "choice-based description definition is scheduled")

        case "Bridge_Definition_Test" =>
          def report(suffix: String) = reports.find(_.name.endsWith("." + suffix)).get
          val good = report("Definition_Fixture")
          check(good.excluded.isEmpty && good.unsupported_axioms.isEmpty,
            "definitions are conservative: " + good.unsupported_axioms.map(_.theorem) +
              good.excluded.map(e => (e.source.theorem, e.oracles)))
          val ids = good.definitions.map(_.id)
          val first = ids.indexWhere(_.endsWith(".first_marker"))
          val second = ids.indexWhere(_.endsWith(".second_marker"))
          check(first >= 0 && second > first, "constant dependency order")
          check(good.definitions.exists(_.kind == "instance_definition"), "overloading retained for I2")
          val td = result.nodes.values.find(_.id.endsWith(".fixture_singleton")).get
          check(td.kind == "type_definition" && td.witness.get.oracles.isEmpty, "checked typedef witness")
          val oracle = report("Oracle_Fixture")
          check(oracle.accepted.exists(_.name.endsWith(".independent")), "independent theorem retained")
          check(oracle.excluded.exists(e => e.source.theorem.endsWith(".indirect") &&
            e.oracles.contains("Pure.skip_proof")), "transitive oracle exclusion")
          check(oracle.excluded.exists(e => e.source.theorem.endsWith(".other_oracle") &&
            e.oracles.exists(_.endsWith(".fixture_oracle"))), "non-sorry oracle exclusion")
          check(result.nodes.values.exists(n => n.id.endsWith(".unsafe_type") &&
            n.witness.get.oracles.contains("Pure.skip_proof")), "unsafe witness inspected")
          for (name <- List("Extra_Axiom_Fixture", "Descendant_Fixture")) {
            val r = report(name)
            check(r.accepted.isEmpty && r.excluded.nonEmpty &&
              r.unsupported_axioms.exists(_.theorem.endsWith(".surprise_axiom")),
              "unsupported axioms propagate to " + name)
          }

        case "AnselmGod" =>
          val expected = Set("AnselmGod.negativity_constraint", "AnselmGod.identity_atomic",
            "AnselmGod.description_axiom")
          check(reports.flatMap(_.unsupported_axioms).map(_.theorem).toSet == expected,
            "AFP axioms are named exactly")
          check(reports.forall(_.accepted.isEmpty) && reports.flatMap(_.excluded).nonEmpty,
            "AFP entry excluded")
        case _ => error("Unexpected definition test session")
      }

      // Missing or stale audits must fail closed, including a same-name changed statement.
      val t = native.theories.find(_.thms.nonEmpty).get
      val a = audit.theories(t.name)
      val thm = t.thms.head
      refused("missing theory audit") {
        Definition_Plan.build(native, audit.copy(theories = audit.theories - t.name), owners)
      }
      refused("missing theorem audit") {
        audit.copy(theories = audit.theories.updated(t.name,
          a.copy(theorems = a.theorems - thm.name))).validate(t)
      }
      refused("stale theorem statement") {
        val changed = thm.copy(content = Some(thm.the_content.copy(
          prop = thm.the_content.prop.copy(term = Term.Const("Pure.dummy_pattern")))))
        audit.validate(t.copy(thms = changed :: t.thms.tail))
      }
      refused("wrong release") { audit.copy(release = "Isabelle-other").validate(t) }
      refused("stale theorem identity") {
        val row = a.theorems(thm.name)
        audit.copy(theories = audit.theories.updated(t.name, a.copy(theorems =
          a.theorems.updated(thm.name, row.copy(serial = row.serial + 1))))).validate(t)
      }
      val type_theory = native.theories.find(_.typedefs.nonEmpty).get
      val td = type_theory.typedefs.head
      val type_audit = audit.theories(type_theory.name)
      refused("missing typedef witness") {
        audit.copy(theories = audit.theories.updated(type_theory.name,
          type_audit.copy(witnesses = type_audit.witnesses - td.axiom_name))).validate(type_theory)
      }
      refused("stale typedef axiom") {
        val witness = type_audit.witnesses(td.axiom_name)
        audit.copy(theories = audit.theories.updated(type_theory.name,
          type_audit.copy(witnesses = type_audit.witnesses.updated(td.axiom_name,
            witness.copy(axiom_digest = "wrong"))))).validate(type_theory)
      }

    }
    Output.writeln("Definitions, exclusions and provenance " + session + ": passed")
  }
}
