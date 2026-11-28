package isabelle.isabelle_bridge

import scala.collection.mutable
import java.nio.charset.StandardCharsets

/** Extended OpenTheory v6 stack-machine article writer. Inputs are private
  * translated syntax; the receiving kernel certifies emitted declarations and terms.
  */
private[isabelle_bridge] object Article_Writer {
  import Statement_Syntax._

  class Refusal(message: String) extends RuntimeException(message)
  private def refuse(message: String): Nothing = throw new Refusal(message)

  case class Names(typ: String => String = identity, constant: String => String = identity,
    cls: String => String = identity)

  def name(raw: String): String = {
    if (!StandardCharsets.UTF_8.newEncoder().canEncode(raw)) refuse("Malformed Unicode in article name")
    if (raw.isEmpty || raw.exists(c => Character.isISOControl(c)))
      refuse("Empty or control character in article name")
    "\"" + raw.replace("\\", "\\\\").replace("\"", "\\\"") + "\""
  }

  // Article variables must be in the global namespace. An injective byte
  // encoding also keeps native Free and Var identities distinct.
  def variable_name(variable: Variable): String = {
    if (variable.index.exists(_ < 0)) refuse("Negative schematic variable index")
    if (!StandardCharsets.UTF_8.newEncoder().canEncode(variable.name))
      refuse("Malformed Unicode in variable name")
    val prefix = variable.index match {
      case None => "f_"
      case Some(i) => "s" + i + "_"
    }
    prefix + variable.name.getBytes(StandardCharsets.UTF_8).map(b => f"${b & 255}%02x").mkString
  }

  def type_variables(t: Typ): Set[Type_Variable] = t match {
    case v: Type_Variable => Set(v)
    case Arrow(a, b) => type_variables(a) ++ type_variables(b)
    case Itself(a) => type_variables(a)
    case Type_Constant(_, ts) => ts.flatMap(type_variables).toSet
    case Prop => Set.empty
  }

  private def validate(t: Expr, environment: List[Typ] = Nil): Set[Type_Variable] = {
    if (environment.size > 512) refuse("Article binding depth limit")
    type_variables(t.typ) ++ (t match {
      case Constant(_, ts, _) => ts.flatMap(type_variables).toSet
      case Bound(i, ty) =>
        if (i < 0 || i >= environment.size || environment(i) != ty)
          refuse("Loose or incorrectly typed article bound variable")
        Set.empty[Type_Variable]
      case _: Free => refuse("Unclosed article term")
      case Abs(ty, body) => validate(body, ty :: environment)
      case App(f, x, ty) =>
        if (f.typ != Arrow(x.typ, ty)) refuse("Ill-typed article application")
        validate(f, environment) ++ validate(x, environment)
    })
  }

  class Writer(extension: Int = 1, names: Names = Names(), share: Boolean = true) {
    if (extension < 1 || extension > 3) refuse("Unsupported article extension version")
    private val header = "6\nversion\n\"opentheory.extended." + extension + "\"\npragma\n"
    private val recorder = if (extension >= 3 && share) Some(new Article_Sharing.Recorder) else None
    recorder.foreach(r => header.linesIterator.foreach(r.add))
    private val output = new StringBuilder(if (recorder.isEmpty) header else "")
    private val types = mutable.Map.empty[Typ, Int]
    private val proof_type_names = mutable.Map.empty[Type_Variable, String]
    private val instance_equations = mutable.Map.empty[(String, List[Typ]), Int]
    private val type_equations = mutable.Map.empty[String, (Int, Int)]
    private val proof_keys = mutable.Set.empty[Int]
    private val retained_proofs = mutable.Set.empty[Int]
    private val free_keys = mutable.Stack.empty[Int]
    private val proof_terms = mutable.Map.empty[(Expr, List[Typ]), Int]
    private var next_key = 0
    private var failed = false
    private var optimized: Option[Article_Sharing.Result] = None
    private def write(body: => Unit): Unit = {
      if (failed) refuse("Article writer previously failed")
      try { body }
      catch { case scala.util.control.NonFatal(exn) => failed = true; throw exn }
    }
    private def token(s: String): Unit = {
      optimized = None
      recorder match {
        case Some(r) => r.add(s)
        case None => output.append(s).append('\n'); ()
      }
    }
    private def push_name(s: String): Unit = token(name(s))
    private def list[A](values: List[A])(push: A => Unit): Unit = {
      values.foreach(push)
      token("nil")
      values.foreach(_ => token("cons"))
    }
    private def remember(): Int = {
      val key = if (free_keys.nonEmpty) free_keys.pop() else {
        val result = next_key
        next_key += 1
        // Version 3 uses virtual scratch handles. The sharing pass allocates
        // bounded physical dictionary slots from the final object lifetimes.
        if (next_key > (if (extension >= 3) 2000000 else 65536)) refuse("Article dictionary limit")
        result
      }
      token(key.toString); token("def")
      key
    }
    private def remember_proof(): Int = {
      val key = remember(); proof_keys += key; key
    }
    def retain_proof(key: Int): Unit = { retained_proofs += key; () }
    def finish_proof(): Unit = write {
      for (key <- proof_keys.toList.sorted if !retained_proofs(key)) {
        token(key.toString); token("remove"); token("pop")
        proof_keys -= key; free_keys.push(key)
      }
      for (key <- proof_terms.values.toList.sorted) {
        token(key.toString); token("remove"); token("pop"); free_keys.push(key)
      }
      proof_terms.clear()
    }
    private def reference(key: Int): Unit = { token(key.toString); token("ref") }

    private def typ(t: Typ): Unit = types.get(t) match {
      case Some(key) => reference(key)
      case None =>
        t match {
          case Type_Variable(v, sort) =>
            push_name(proof_type_names.getOrElse(Type_Variable(v, sort), variable_name(v)))
            if (sort.isEmpty) token("varType")
            else { list(sort)(c => push_name(names.cls(c))); token("sortedVarType") }
          case _ =>
            val (operator, arguments) = t match {
              case Prop => ("bool", Nil)
              case Arrow(a, b) => ("->", List(a, b))
              case Itself(a) => ("core.itself", List(a))
              case Type_Constant(n, ts) => (n, ts)
              case _ => refuse("Unexpected article type")
            }
            push_name(names.typ(operator)); token("typeOp"); list(arguments)(typ); token("opType")
        }
        types(t) = remember()
    }

    private def variable(depth: Int, ty: Typ): Unit = {
      push_name("b" + depth); typ(ty); token("var")
    }

    private def term(t: Expr, environment: List[Typ] = Nil): Unit = {
      if (extension < 3) raw_term(t, environment)
      else proof_terms.get((t, environment)) match {
        case Some(key) => reference(key)
        case None => raw_term(t, environment); proof_terms((t, environment)) = remember()
      }
    }

    private def raw_term(t: Expr, environment: List[Typ]): Unit = t match {
      case Constant(symbol, _, ty) =>
        symbol match {
          case Core("type") => push_name("core.TYPE")
          case Core(n) =>
            // These keys are already canonical escaped OpenTheory names.
            val canonical = article_names.getOrElse(n, refuse("Unknown article core symbol " + n))
            token("\"" + canonical + "\"")
          case Imported(n) => push_name(names.constant(n))
          case Class_Predicate(n) => push_name("class." + names.cls(n))
          case Description => push_name("HOL.The")
        }
        token("const"); typ(ty); token("constTerm")
      case Bound(i, ty) => variable(environment.size - i - 1, ty); token("varTerm")
      case Abs(ty, body) =>
        variable(environment.size, ty); term(body, ty :: environment); token("absTerm")
      case App(f, x, _) => term(f, environment); term(x, environment); token("appTerm")
      case Free(id, ty) => push_name("p" + id); typ(ty); token("var"); token("varTerm")
    }

    // Private proof emitter: open terms are permitted here; statement and
    // declaration entry points still validate their closed inputs above.
    def proof_term(command: String, t: Expr): Int = {
      var key = -1
      write { term(t); token(command); key = remember_proof(); token("pop") }
      key
    }

    def proof_rule(command: String, premises: List[Int]): Int = {
      var key = -1
      write { premises.foreach(reference); token(command); key = remember_proof(); token("pop") }
      key
    }

    def proof_abstract(variable: Free, premise: Int): Int = {
      var key = -1
      write {
        push_name("p" + variable.id); typ(variable.typ); token("var")
        reference(premise); token("absThm"); key = remember_proof(); token("pop")
      }
      key
    }

    def proof_type_name(t: Type_Variable, name: String): Unit = {
      require(!types.contains(t), "Type already emitted before assigning its article name")
      require(!proof_type_names.values.toSet(name), "Repeated article type name")
      proof_type_names(t) = name
    }

    def proof_types(premise: Int, substitutions: List[(Type_Variable, Typ)]): Int = {
      proof_named_types(premise, substitutions.map { case (v, t) =>
        (proof_type_names.getOrElse(v, variable_name(v.variable)), t)
      })
    }

    def proof_named_types(premise: Int, substitutions: List[(String, Typ)]): Int = {
      var key = -1
      write {
        list(substitutions) { case (v, t) =>
          push_name(v); typ(t)
          token("nil"); token("cons"); token("cons")
        }
        token("nil"); token("nil"); token("cons"); token("cons")
        reference(premise); token("subst"); key = remember_proof(); token("pop")
      }
      key
    }

    def proof_propositions(premise: Int, substitutions: List[(Free, Expr)]): Int = {
      require(substitutions.forall { case (v, t) => v.typ == Prop && t.typ == Prop },
        "Expected proposition substitution")
      proof_substitution(premise, substitutions)
    }

    def proof_substitution(premise: Int, substitutions: List[(Free, Expr)]): Int = {
      var key = -1
      write {
        token("nil") // no type substitutions
        list(substitutions) { case (v, t) =>
          require(v.typ == t.typ, "Proof substitution type mismatch")
          push_name("p" + v.id); typ(v.typ); token("var"); term(t)
          token("nil"); token("cons"); token("cons")
        }
        token("nil"); token("cons"); token("cons")
        reference(premise); token("subst"); key = remember_proof(); token("pop")
      }
      key
    }

    def proof_definition(symbol: Symbol, body: Expr): Int = {
      var key = -1
      write {
        validate(body)
        symbol match {
          case Core(n) => token("\"" + article_names.getOrElse(n, refuse("Unknown core definition")) + "\"")
          case Imported(n) => push_name(names.constant(n))
          case _ => refuse("Unsupported proof definition symbol")
        }
        term(body); token("defineConst"); key = remember_proof(); token("pop"); token("pop")
      }
      key
    }

    def proof_export(premise: Int, conclusion: Expr, hypotheses: List[Expr]): Unit = write {
      reference(premise); list(hypotheses)(t => term(t)); term(conclusion); token("thm")
    }

    def proof_citation(source: Source, conclusion: Expr): Int = {
      var key = -1
      write {
        list(List(source.prover, source.release, source.session, source.theory, source.theorem))(push_name)
        token("source"); token("nil"); term(conclusion); token("axiom")
        key = remember_proof(); token("pop")
      }
      key
    }

    def proof_membership(t: Typ, cls: String): Int = {
      var key = -1
      write {
        typ(t); push_name(names.cls(cls)); token("ofClass"); key = remember_proof(); token("pop")
      }
      key
    }

    def proof_existing_definition(symbol: Symbol): Int = {
      var key = -1
      write {
        if (extension < 3) refuse("Definition equations require opentheory.extended.3")
        symbol match {
          case Imported(n) => push_name(names.constant(n))
          case Class_Predicate(n) => push_name("class." + names.cls(n))
          case _ => refuse("Expected an existing native definition")
        }
        token("const"); token("definitionThm"); key = remember_proof(); token("pop")
      }
      key
    }

    def definition(symbol: String, body: Expr): Unit = write {
      validate(body)
      push_name(names.constant(symbol)); term(body); token("defineConst"); token("pop"); token("pop")
    }

    def type_declaration(symbol: String, parameters: List[Type_Variable]): Unit = write {
      typ(Type_Constant(symbol, parameters)); token("pop")
    }

    def constant_declaration(symbol: String, ty: Typ, overloaded: Boolean): Unit = write {
      push_name(names.constant(symbol))
      if (overloaded) { typ(ty); token("overloadedConst") }
      else { token("const"); typ(ty); token("constTerm") }
      token("pop")
    }

    def class_definition(symbol: String, supers: List[String], parameters: List[String], axiom: Expr): Unit = write {
      if (axiom.typ != Prop) refuse("Class axiom is not a proposition")
      if (validate(axiom).size > 1) refuse("Class axiom has more than one type variable")
      push_name(names.cls(symbol)); list(supers)(c => push_name(names.cls(c)))
      list(parameters) { n => push_name(names.constant(n)); token("const") }
      term(axiom); token("defineClass"); token("pop")
    }

    def instance_definition(symbol: String, arguments: List[Typ], body: Expr): Unit = write {
      validate(body)
      push_name(names.constant(symbol)); token("const"); list(arguments)(typ)
      term(body); token("defineInstance")
      if (extension >= 3) instance_equations((symbol, arguments)) = remember()
      token("pop")
    }

    def instance_equation(symbol: String, arguments: List[Typ]): Int =
      instance_equations.getOrElse((symbol, arguments), refuse("Missing emitted instance equation: " + symbol))

    def instance(operator: String, sorts: List[List[String]], cls: String, witness: Statement): Unit = write {
      push_name(names.typ(operator)); token("typeOp"); list(sorts)(s => list(s)(c => push_name(names.cls(c))))
      push_name(names.cls(cls)); theorem(witness, publish = false); token("instance")
    }

    def membership(t: Typ, cls: String): Unit = write {
      typ(t); push_name(names.cls(cls)); token("ofClass"); token("pop")
    }

    def class_relation(subclass: String, superclass: String, witness: Statement): Unit = write {
      if (extension < 2) refuse("Class relations require opentheory.extended.2")
      push_name(names.cls(subclass)); push_name(names.cls(superclass))
      theorem(witness, publish = false); token("classRelation")
    }

    def type_definition(symbol: String, abstraction: String, representation: String,
      parameters: List[Type_Variable], witness: Statement): Unit = write {
      // The kernel's nonemptiness obligation is explicitly exists x. P x.
      // Preserve an application to a lambda in the article even when the
      // supplied predicate is a partially applied constant. Its beta-normal
      // proposition is unchanged, and the reader checks that same theorem.
      val predicate_application = witness.formula.term match {
        case application @ App(_: Abs, _, Prop) => application
        case App(f, x, Prop) =>
          val builder = new Builder(depth => if (depth > 512) refuse("Type witness depth limit"))
          val predicate = Abs(x.typ, builder.apply(builder.shift(f, 1), Bound(0, x.typ)))
          App(predicate, x, Prop)
        case _ => refuse("Type definition witness is not a predicate application")
      }
      // defineTypeOp carries names. Its reader resolves them against the raw
      // predicate, whose sortedVarType nodes retain the exact class constraints.
      val predicate_parameters = validate(predicate_application.function)
      if (parameters.map(_.variable).distinct.size != parameters.size ||
          parameters.toSet != predicate_parameters)
        refuse("Type definition parameters do not uniquely name the predicate variables")
      push_name(names.typ(symbol)); push_name(names.constant(abstraction)); push_name(names.constant(representation))
      list(parameters)(p => push_name(variable_name(p.variable)))
      theorem(witness.copy(formula = witness.formula.copy(term = predicate_application)), publish = false)
      token("defineTypeOp")
      if (extension >= 3) {
        val second = remember(); token("pop")
        val first = remember(); token("pop")
        type_equations(symbol) = (first, second)
        (1 to 3).foreach(_ => token("pop"))
      }
      else (1 to 5).foreach(_ => token("pop"))
    }

    def type_definition_equations(symbol: String): (Int, Int) =
      type_equations.getOrElse(symbol, refuse("Missing emitted type-definition equations: " + symbol))

    private def theorem(statement: Statement, publish: Boolean): Unit = {
      val used = validate(statement.formula.term)
      if (statement.formula.term.typ != Prop) refuse("Article statement is not a proposition")
      if (statement.formula.types.toSet != used)
        refuse("Article format cannot retain unused or unlisted type parameters at " +
          statement.source.theory + ":" + statement.source.theorem +
          "; declared=" + statement.formula.types.mkString(",") + "; used=" + used.mkString(","))
      val source = statement.source
      val fields = List(source.prover, source.release, source.session, source.theory, source.theorem)
      fields.foreach(name)
      // Preserve one shared, closed proposition for axiom and thm, avoiding
      // separate serializations whose binder choices might drift.
      term(statement.formula.term)
      val key = remember()
      token("pop")
      list(fields)(push_name); token("source")
      token("nil"); reference(key); token("axiom")
      if (publish) { token("nil"); reference(key); token("thm") }
      token(key.toString); token("remove"); token("pop")
    }

    def statement(statement: Statement): Unit = write { theorem(statement, publish = true) }

    def sharing: Option[Article_Sharing.Statistics] = {
      result
      optimized.map(_.statistics)
    }
    def result: String = {
      if (failed) refuse("Cannot publish an article after an emission failure")
      recorder match {
        case None => output.toString
        case Some(r) =>
          if (optimized.isEmpty) write { optimized = Some(r.result) }
          optimized.get.text
      }
    }
  }
}

/** R-6: stable native identities independent of the importing session and emission order. */
private[isabelle_bridge] object Native_Names {
  private val mapped_types = Set("bool", "->", "core.itself", "Set.set", "Nat.ind")
  private val mapped_constants = Set("HOL.The", "Set.Collect", "Set.member", "Nat.Suc_Rep", "Nat.Zero_Rep")

  // Dots separate the first four fields. Only the final native-name field
  // may contain a literal dot; percent itself is escaped in every field.
  private def encode(value: String, native: Boolean = false): String = {
    Article_Writer.name(value) // Refuse empty, malformed or control-bearing fields.
    value.getBytes(StandardCharsets.UTF_8).map { b =>
      val c = b & 255
      if (c >= 65 && c <= 90 || c >= 97 && c <= 122 || c >= 48 && c <= 57 ||
          c == 95 || c == 45 || native && c == 46) c.toChar.toString
      else f"%%$c%02X"
    }.mkString
  }

  def apply(release: String, owners: Map[(String, String), String]): Article_Writer.Names = {
    val prefix = "Isabelle." + encode(release) + "."
    def key(kind: String, name: String): String = {
      val owner = owners.getOrElse((kind, name),
        throw new Article_Writer.Refusal("Missing native declaration owner: " + kind + ":" + name))
      prefix + encode(owner) + "." + kind + "." + encode(name, native = true)
    }
    Article_Writer.Names(
      n => if (mapped_types(n)) n else key("type", n),
      n => if (mapped_constants(n)) n else key("constant", n),
      n => if (n == "HOL.type") n else key("class", n))
  }

  def apply(plan: Definition_Plan.Result): Article_Writer.Names = {
    val entries = plan.nodes.values.toList.flatMap { n =>
      val split = n.id.indexOf(':')
      val kind = n.id.substring(0, split)
      val named = if (Set("type", "constant", "class")(kind))
        List((kind, n.id.substring(split + 1)) -> n.source.session)
      else Nil
      // A typedef owns its abstraction/representation parts even when
      // Isabelle omits these internal constants from the exported signature.
      named ++ n.type_definition.toList.flatMap(d =>
        List(d.abs_name, d.rep_name).map(name => ("constant", name) -> n.source.session))
    }
    val owners = entries.groupMap(_._1)(_._2).map { case (key, values) =>
      if (values.distinct.size != 1)
        throw new Article_Writer.Refusal("Conflicting native declaration owners: " + key)
      key -> values.head
    }
    apply(plan.release, owners)
  }
}
