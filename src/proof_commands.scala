package isabelle.isabelle_bridge

/** Equality-based derivations of the Pure logical rules in the existing
  * article language. Metadata is checked again by the receiving kernel.
  */
private[isabelle_bridge] object Proof_Commands {
  import Statement_Syntax._

  class Logic(writer: Article_Writer.Writer, max_nodes: Int = 1000000) {
    case class Proof(key: Int, conclusion: Expr, hypotheses: Set[Expr])
    private var remaining = max_nodes
    private var next_variable = 1000000
    // A theory may contain many roots; each gets the same bounded work quota.
    // Fresh variable identities and retained checked definitions span roots.
    private val normal_forms = new java.util.IdentityHashMap[Expr, Expr]
    private val beta_proofs = scala.collection.mutable.Map.empty[Expr, Proof]
    def begin_root(): Unit = { remaining = max_nodes; normal_forms.clear(); beta_proofs.clear() }
    private def spend(depth: Int = 0): Unit = {
      remaining -= 1
      require(remaining >= 0, "Proof translation resource limit: work quota " + max_nodes)
      require(depth <= 512, "Proof translation resource limit: term depth " + depth)
    }
    val builder = new Builder(spend)
    def fresh(ty: Typ): Free = {
      spend(); val result = Free(next_variable, ty); next_variable += 1; result
    }
    def lam(v: Free, body: Expr): Expr = Abs(v.typ, builder.abstract_free(body, v))
    def apply(f: Expr, x: Expr): Expr = builder.apply(f, x)
    private def raw_app(f: Expr, x: Expr): Expr = f.typ match {
      case Arrow(a, b) if a == x.typ => App(f, x, b)
      case _ => throw new IllegalArgumentException("Ill-typed proof application")
    }
    def eq(a: Expr, b: Expr): Expr = apply(apply(core("eq", List(a.typ)), a), b)
    def imp(p: Expr, q: Expr): Expr = apply(apply(core("imp"), p), q)
    def both(p: Expr, q: Expr): Expr = apply(apply(core("and"), p), q)
    def all(v: Free, p: Expr): Expr = apply(core("forall", List(v.typ)), lam(v, p))
    private def binary(t: Expr, name: String): (Expr, Expr) = t match {
      case App(App(Constant(Core(n), _, _), p, _), q, Prop) if n == name => (p, q)
      case _ => throw new IllegalArgumentException("Expected " + name + " in proof")
    }
    private def sides(p: Proof): (Expr, Expr) = binary(p.conclusion, "eq")
    private def unary(command: String, t: Expr, conclusion: Expr, hypotheses: Set[Expr]): Proof = {
      spend(); Proof(writer.proof_term(command, t), conclusion, hypotheses)
    }
    private def rule(command: String, ps: List[Proof], conclusion: Expr,
      hypotheses: Set[Expr]): Proof = {
      spend(); Proof(writer.proof_rule(command, ps.map(_.key)), conclusion, hypotheses)
    }
    def refl(t: Expr): Proof = unary("refl", t, eq(t, t), Set.empty)
    def assume(t: Expr): Proof = {
      require(t.typ == Prop, "Non-propositional hypothesis")
      unary("assume", t, t, Set(t))
    }
    def sym(p: Proof): Proof = {
      val (a, b) = sides(p); rule("sym", List(p), eq(b, a), p.hypotheses)
    }
    def trans(p: Proof, q: Proof): Proof = {
      val (a, b) = sides(p); val (c, d) = sides(q)
      require(b == c, "Transitivity middle term mismatch")
      rule("trans", List(p, q), eq(a, d), p.hypotheses ++ q.hypotheses)
    }
    private def raw_apply(p: Proof, q: Proof): Proof = {
      val (a, b) = sides(p); val (c, d) = sides(q)
      rule("appThm", List(p, q), eq(raw_app(a, c), raw_app(b, d)), p.hypotheses ++ q.hypotheses)
    }
    private def occurs(v: Free, t: Expr): Boolean = {
      spend()
      t match {
        case f: Free => f == v
        case Abs(_, b) => occurs(v, b)
        case App(f, x, _) => occurs(v, f) || occurs(v, x)
        case _ => false
      }
    }
    def abstract_rule(v: Free, p: Proof): Proof = {
      require(!p.hypotheses.exists(occurs(v, _)), "Abstraction variable occurs in a hypothesis")
      val (a, b) = sides(p)
      spend(); Proof(writer.proof_abstract(v, p.key), eq(lam(v, a), lam(v, b)), p.hypotheses)
    }
    def eq_mp(e: Proof, p: Proof): Proof = {
      val (a, b) = sides(e)
      require(a == p.conclusion && a.typ == Prop, "eqMp antecedent mismatch")
      rule("eqMp", List(e, p), b, e.hypotheses ++ p.hypotheses)
    }
    def antisym(p: Proof, q: Proof): Proof =
      rule("deductAntisym", List(p, q), eq(p.conclusion, q.conclusion),
        (p.hypotheses - q.conclusion) ++ (q.hypotheses - p.conclusion))

    private def normal(t: Expr, depth: Int = 0): Expr = {
      spend(depth)
      val cached = normal_forms.get(t)
      if (cached != null) cached
      else {
        val result = t match {
          case App(f, x, _) => apply(normal(f, depth + 1), normal(x, depth + 1))
          case Abs(a, b) => Abs(a, normal(b, depth + 1))
          case _ => t
        }
        if (normal_forms.size() < 100000) normal_forms.put(t, result)
        result
      }
    }
    private def open(body: Expr, argument: Expr, level: Int = 0): Expr = {
      spend(level)
      body match {
        case Bound(i, _) if i == level => builder.shift(argument, level)
        case Bound(i, ty) if i > level => Bound(i - 1, ty)
        case Abs(a, b) => Abs(a, open(b, argument, level + 1))
        case App(f, x, ty) => App(open(f, argument, level), open(x, argument, level), ty)
        case _ => body
      }
    }
    // Retain explicit betaConv steps so the article is also valid for a
    // syntactic OpenTheory checker, not just a beta-normalizing kernel.
    def beta(t: Expr): Proof = {
      spend()
      beta_proofs.get(t) match {
        case Some(p) => p
        case None =>
          val proof = beta_checked(t)
          // These are assumption-free equalities for the actual input term,
          // including its free-variable identities. Reusing one also avoids
          // generating fresh proof-only binders for the same conversion.
          if (beta_proofs.size < 100000) beta_proofs(t) = proof
          proof
      }
    }
    private def beta_checked(t: Expr): Proof = {
      if (normal(t) == t) refl(t)
      else t match {
        case App(f @ Abs(_, body), argument, _) if normal(f) == f && normal(argument) == argument =>
          val step = open(body, argument)
          val reduced = unary("betaConv", t, eq(t, step), Set.empty)
          if (normal(step) == step) reduced else trans(reduced, beta(step))
        case App(f, x, _) =>
          val congruence = raw_apply(beta(f), beta(x))
          val right = sides(congruence)._2
          right match {
            case App(Abs(_, body), argument, _) =>
              val step = open(body, argument)
              val reduced = unary("betaConv", right, eq(right, step), Set.empty)
              trans(trans(congruence, reduced), beta(step))
            case _ => congruence
          }
        case Abs(a, b) =>
          val v = fresh(a)
          abstract_rule(v, beta(open(b, v)))
        case _ => throw new IllegalArgumentException("Cannot beta-normalize term")
      }
    }
    def normalize(p: Proof): Proof =
      if (normal(p.conclusion) == p.conclusion) p else eq_mp(beta(p.conclusion), p)
    def app_rule(p: Proof, q: Proof): Proof = normalize(raw_apply(p, q))
    private def retain(p: Proof): Proof = { writer.retain_proof(p.key); p }
    private def define(symbol: Symbol, body: Expr, constant: Expr): Proof =
      retain(Proof(writer.proof_definition(symbol, body), eq(constant, body), Set.empty))
    private def applied(definition: Proof, args: Expr*): Proof =
      args.foldLeft(definition)((p, a) => app_rule(p, refl(a)))

    def inst_types(p: Proof, substitutions: List[(Type_Variable, Typ)]): Proof = {
      val mapping = substitutions.toMap
      require(mapping.size == substitutions.size, "Duplicate proof type substitution")
      def ty(t: Typ): Typ = { spend(); t match {
        case v: Type_Variable => mapping.getOrElse(v, v)
        case Arrow(a, b) => Arrow(ty(a), ty(b))
        case Itself(a) => Itself(ty(a))
        case Type_Constant(n, ts) => Type_Constant(n, ts.map(ty))
        case Prop => Prop
      } }
      def term(t: Expr): Expr = { spend(); t match {
        case Constant(s, ts, a) => Constant(s, ts.map(ty), ty(a))
        case Free(i, a) => Free(i, ty(a))
        case Bound(i, a) => Bound(i, ty(a))
        case Abs(a, b) => Abs(ty(a), term(b))
        case App(f, x, a) => App(term(f), term(x), ty(a))
      } }
      Proof(writer.proof_types(p.key, substitutions), term(p.conclusion), p.hypotheses.map(term))
    }

    private val p = fresh(Prop)
    private val q = fresh(Prop)
    private val identity = lam(p, p)
    private val true_def = define(Core("true"), eq(identity, identity), core("true"))
    val truth: Proof = retain(eq_mp(sym(true_def), refl(identity)))
    private val f = fresh(Arrow(Prop, Arrow(Prop, Prop)))
    private val and_body = lam(p, lam(q, eq(lam(f, apply(apply(f, p), q)),
      lam(f, apply(apply(f, core("true")), core("true"))))))
    private val and_def = define(Core("and"), and_body, core("and"))
    private val imp_def = define(Core("imp"), lam(p, lam(q, eq(both(p, q), p))), core("imp"))
    // bool-def-1.11's checked NameMap uses the literal type variable A.
    private val alpha = Type_Variable(Variable("A"), Nil)
    writer.proof_type_name(alpha, "A")
    private val all_def = {
      val v = fresh(Arrow(alpha, Prop)); val x = fresh(alpha)
      define(Core("forall"), lam(v, eq(v, lam(x, core("true")))), core("forall", List(alpha)))
    }
    private val all_defs = scala.collection.mutable.Map[Typ, Proof](alpha -> all_def)
    private val definitions = scala.collection.mutable.Map[(String, List[Typ]), Proof](
      ("true", Nil) -> true_def, ("and", Nil) -> and_def, ("imp", Nil) -> imp_def,
      ("forall", List(alpha)) -> all_def)
    def core_definition(constant: Constant): Proof = constant match {
      case Constant(Core(name), arguments, _) =>
        definitions.getOrElseUpdate((name, arguments), retain({
          if (arguments.nonEmpty && arguments != List(alpha)) {
            require(arguments.size == 1, "Core definition type arity")
            inst_types(core_definition(core(name, List(alpha))), List(alpha -> arguments.head))
          }
          else {
            val p = fresh(Prop); val q = fresh(Prop); val r = fresh(Prop)
            val pred = fresh(Arrow(alpha, Prop)); val x = fresh(alpha); val y = fresh(alpha)
            val body = name match {
              case "false" => all(p, p)
              case "not" => lam(p, imp(p, core("false")))
              case "or" => lam(p, lam(q, all(r, imp(imp(p, r), imp(imp(q, r), r)))))
              case "exists" => lam(pred, all(r, imp(all(x, imp(apply(pred, x), r)), r)))
              case "unique" =>
                lam(pred, both(apply(core("exists", List(alpha)), pred),
                  all(x, all(y, imp(both(apply(pred, x), apply(pred, y)), eq(x, y))))))
              case "if" =>
                val z = fresh(alpha)
                val condition = lam(z, both(imp(eq(p, core("true")), eq(z, x)),
                  imp(eq(p, core("false")), eq(z, y))))
                lam(p, lam(x, lam(y, apply(core("choice", List(alpha)), condition))))
              case _ => throw new IllegalArgumentException("Unsupported core definition " + name)
            }
            define(Core(name), body, constant)
          }
        }))
      case _ => throw new IllegalArgumentException("Expected a logical constant")
    }
    private val forall_definition_schemas = scala.collection.mutable.Map.empty[Typ, (Free, Proof)]
    private def forall_definition(predicate: Expr): Proof = predicate.typ match {
      case Arrow(a, Prop) =>
        val definition = all_defs.getOrElseUpdate(a, retain(inst_types(all_def, List(alpha -> a))))
        if (!forall_definition_schemas.contains(a) && forall_definition_schemas.size >= 4096)
          applied(definition, predicate)
        else {
          val (f, schema) = forall_definition_schemas.getOrElseUpdate(a, {
            val f = fresh(Arrow(a, Prop))
            (f, retain(applied(definition, f)))
          })
          // Derive this definition instance once per type, then substitute
          // the actual predicate through the checked article rule. Preserve
          // explicit beta conversions when its syntax still needs them.
          val conclusion = eq(apply(core("forall", List(a)), predicate),
            eq(predicate, Abs(a, core("true"))))
          normalize(Proof(writer.proof_substitution(schema.key, List(f -> predicate)),
            conclusion, Set.empty))
        }
      case _ => throw new IllegalArgumentException("Expected a predicate")
    }
    private def true_eq(p: Proof): Proof = antisym(p, truth)
    private def from_true(p: Proof): Proof = eq_mp(sym(p), truth)
    private def raw_and_intro(p: Proof, q: Proof): Proof = {
      val v = fresh(Arrow(Prop, Arrow(Prop, Prop)))
      val equation = abstract_rule(v, app_rule(app_rule(refl(v), true_eq(p)), true_eq(q)))
      eq_mp(sym(applied(and_def, p.conclusion, q.conclusion)), equation)
    }
    private def raw_and_select(p: Proof, right: Boolean): Proof = {
      val (a, b) = binary(p.conclusion, "and")
      val equation = eq_mp(applied(and_def, a, b), p)
      val x = fresh(Prop); val y = fresh(Prop)
      from_true(app_rule(equation, refl(lam(x, lam(y, if (right) y else x)))))
    }
    // Prove these fixed schemas once with equality rules. Instantiate their
    // actual proposition variables, then discharge each hypothesis with the
    // supplied checked proof. No statement-only or external citation is used.
    private lazy val and_intro_schema = retain(raw_and_intro(assume(p), assume(q)))
    private lazy val and_left_schema = retain(raw_and_select(assume(both(p, q)), false))
    private lazy val and_right_schema = retain(raw_and_select(assume(both(p, q)), true))
    private lazy val imp_definition_schema = retain(applied(imp_def, p, q))
    private lazy val imp_elim_schema = retain(raw_imp_elim(assume(imp(p, q)), assume(p)))
    private def propositions(schema: Proof, a: Expr, b: Expr): Proof = {
      require(a.typ == Prop && b.typ == Prop, "Expected proposition instances")
      def term(t: Expr, depth: Int = 0): Expr = {
        spend(depth)
        t match {
          case v: Free if v == p => a
          case v: Free if v == q => b
          case App(f, x, ty) => App(term(f, depth + 1), term(x, depth + 1), ty)
          case Abs(ty, body) => Abs(ty, term(body, depth + 1))
          case _ => t
        }
      }
      Proof(writer.proof_propositions(schema.key, List(p -> a, q -> b)),
        term(schema.conclusion), schema.hypotheses.map(term(_)))
    }
    private def imp_definition(a: Expr, b: Expr): Proof =
      normalize(propositions(imp_definition_schema, a, b))
    private def prove_hyp(evidence: Proof, target: Proof): Proof =
      rule("proveHyp", List(evidence, target), target.conclusion,
        evidence.hypotheses ++ (target.hypotheses - evidence.conclusion))
    def and_intro(p: Proof, q: Proof): Proof =
      prove_hyp(q, prove_hyp(p, propositions(and_intro_schema, p.conclusion, q.conclusion)))
    def and_select(p: Proof, right: Boolean): Proof = {
      val (a, b) = binary(p.conclusion, "and")
      prove_hyp(p, propositions(if (right) and_right_schema else and_left_schema, a, b))
    }
    def imp_intro(p: Expr, q: Proof): Proof = {
      val pair = and_intro(assume(p), q)
      val from_pair = and_select(assume(both(p, q.conclusion)), right = false)
      eq_mp(sym(imp_definition(p, q.conclusion)), antisym(pair, from_pair))
    }
    private def raw_imp_elim(p: Proof, q: Proof): Proof = {
      val (a, b) = binary(p.conclusion, "imp")
      val equation = eq_mp(imp_definition(a, b), p)
      raw_and_select(eq_mp(sym(equation), q), right = true)
    }
    def imp_elim(p: Proof, q: Proof): Proof = {
      val (a, b) = binary(p.conclusion, "imp")
      require(q.conclusion == a, "Implication antecedent mismatch")
      prove_hyp(q, prove_hyp(p, propositions(imp_elim_schema, a, b)))
    }
    def forall_intro(v: Free, p: Proof): Proof = {
      val predicate = lam(v, p.conclusion)
      eq_mp(sym(forall_definition(predicate)), abstract_rule(v, true_eq(p)))
    }
    private def raw_forall_elim(p: Proof, x: Expr): Proof = p.conclusion match {
      case App(Constant(Core("forall"), _, _), predicate, Prop) =>
        from_true(app_rule(eq_mp(forall_definition(predicate), p), refl(x)))
      case _ => throw new IllegalArgumentException("Expected universal quantification")
    }
    private val forall_schemas = scala.collection.mutable.Map.empty[Typ, (Free, Free, Proof)]
    def forall_elim(p: Proof, x: Expr): Proof = p.conclusion match {
      case App(Constant(Core("forall"), _, _), predicate, Prop) =>
        require(predicate.typ == Arrow(x.typ, Prop), "Universal instance type mismatch")
        if (!forall_schemas.contains(x.typ) && forall_schemas.size >= 4096) raw_forall_elim(p, x)
        else {
          val (f, v, schema) = forall_schemas.getOrElseUpdate(x.typ, {
            val f = fresh(Arrow(x.typ, Prop)); val v = fresh(x.typ)
            val premise = apply(core("forall", List(x.typ)), f)
            (f, v, retain(raw_forall_elim(assume(premise), v)))
          })
          val instantiated = Proof(writer.proof_substitution(schema.key, List(f -> predicate, v -> x)),
            raw_app(predicate, x), Set(p.conclusion))
          // Preserve syntactic OpenTheory beta conversion after substituting
          // a lambda predicate; the receiving kernel also normalizes it.
          normalize(prove_hyp(p, instantiated))
        }
      case _ => throw new IllegalArgumentException("Expected universal quantification")
    }
    def citation(source: Source, conclusion: Expr): Proof =
      Proof(writer.proof_citation(source, conclusion), conclusion, Set.empty)
    def membership(t: Typ, cls: String): Proof =
      Proof(writer.proof_membership(t, cls), apply(class_predicate(cls, t), core("type", List(t))), Set.empty)
    def definition(symbol: Symbol, constant: Expr, body: Expr): Proof =
      Proof(writer.proof_existing_definition(symbol), eq(constant, body), Set.empty)
    def class_definition(cls: String, alpha: Typ, body: Expr, has_parameters: Boolean): Proof = {
      val symbol = Class_Predicate(cls)
      val key = writer.proof_existing_definition(symbol)
      // A class axiom with no type occurrence receives the kernel's default
      // parameter a. Instantiate it explicitly to the native proof parameter.
      val tyvars = Article_Writer.type_variables(body.typ) ++ expression_types(body)
      val instantiated = if (tyvars.isEmpty && !has_parameters)
        writer.proof_named_types(key, List("a" -> alpha)) else key
      val v = fresh(Itself(alpha))
      Proof(instantiated, eq(class_predicate(cls, alpha), lam(v, body)), Set.empty)
    }
    def instance_definition(symbol: String, arguments: List[Typ], constant: Expr, body: Expr): Proof =
      Proof(writer.instance_equation(symbol, arguments), eq(constant, body), Set.empty)
    def type_definition(symbol: String, abs: Expr, rep: Expr, predicate: Expr): (Proof, Proof) = {
      val (new_type, old_type) = rep.typ match {
        case Arrow(a, b) if abs.typ == Arrow(b, a) => (a, b)
        case _ => throw new IllegalArgumentException("Malformed type-definition functions")
      }
      val x = fresh(new_type); val y = fresh(old_type)
      val keys = writer.type_definition_equations(symbol)
      (Proof(keys._1, eq(lam(x, apply(abs, apply(rep, x))), lam(x, x)), Set.empty),
       Proof(keys._2, eq(lam(y, eq(apply(rep, apply(abs, y)), y)), lam(y, apply(predicate, y))), Set.empty))
    }
    private def expression_types(t: Expr): Set[Type_Variable] = {
      spend()
      Article_Writer.type_variables(t.typ) ++ (t match {
        case Abs(_, b) => expression_types(b)
        case App(f, x, _) => expression_types(f) ++ expression_types(x)
        case _ => Set.empty[Type_Variable]
      })
    }
    def and_church(p: Expr, q: Expr): Proof = {
      val r = fresh(Prop)
      val h = imp(p, imp(q, r))
      val a = assume(both(p, q))
      val forward = forall_intro(r, imp_intro(h,
        imp_elim(imp_elim(assume(h), and_select(a, false)), and_select(a, true))))
      val encoded = forward.conclusion
      val pair = imp_intro(p, imp_intro(q, and_intro(assume(p), assume(q))))
      val backward = imp_elim(forall_elim(assume(encoded), both(p, q)), pair)
      return antisym(backward, forward)
    }
    def exists_intro(predicate: Expr, witness: Expr, evidence: Proof): Proof = {
      val p = fit(evidence, apply(predicate, witness))
      val goal = fresh(Prop); val x = fresh(witness.typ)
      val branch = all(x, imp(apply(predicate, x), goal))
      val encoded = forall_intro(goal, imp_intro(branch,
        imp_elim(forall_elim(assume(branch), witness), p)))
      val definition = applied(core_definition(core("exists", List(witness.typ))), predicate)
      eq_mp(sym(definition), encoded)
    }
    def exists_elim(existence: Proof, variable: Free, branch: Proof): Proof = {
      require(!occurs(variable, branch.conclusion), "Existential variable escapes into conclusion")
      val predicate = existence.conclusion match {
        case App(Constant(Core("exists"), List(a), _), p, Prop) if a == variable.typ => p
        case _ => throw new IllegalArgumentException("Expected existential proposition")
      }
      val discharged = forall_intro(variable, imp_intro(apply(predicate, variable), branch))
      val definition = applied(core_definition(core("exists", List(variable.typ))), predicate)
      imp_elim(forall_elim(eq_mp(definition, existence), branch.conclusion), discharged)
    }
    def native_unique(predicate: Expr): Proof = {
      val Arrow(a, Prop) = predicate.typ: @unchecked
      val x = fresh(a); val y = fresh(a); val z = fresh(a)
      val px = apply(predicate, x); val py = apply(predicate, y); val pz = apply(predicate, z)
      val definition = applied(core_definition(core("unique", List(a))), predicate)
      val unique = apply(core("unique", List(a)), predicate)
      val parts = eq_mp(definition, assume(unique))
      val both_unique = and_select(parts, true)
      val yx = sym(imp_elim(forall_elim(forall_elim(both_unique, x), y),
        and_intro(assume(px), assume(py))))
      val witness_body = both(px, all(y, imp(py, eq(y, x))))
      val native_predicate = lam(x, witness_body)
      val branch = exists_intro(native_predicate, x,
        and_intro(assume(px), forall_intro(y, imp_intro(py, yx))))
      val forward = exists_elim(and_select(parts, false), x, branch)
      val native = forward.conclusion
      val witness = assume(apply(native_predicate, z))
      val unique_z = and_select(witness, true)
      val pair = assume(both(px, py))
      val xz = imp_elim(forall_elim(unique_z, x), and_select(pair, false))
      val yz = imp_elim(forall_elim(unique_z, y), and_select(pair, true))
      val uniqueness = forall_intro(x, forall_intro(y,
        imp_intro(both(px, py), trans(xz, sym(yz)))))
      val existence = exists_intro(predicate, z, and_select(witness, false))
      val backward = exists_elim(assume(native), z, eq_mp(sym(definition), and_intro(existence, uniqueness)))
      antisym(backward, forward)
    }
    private def false_elim(p: Proof, goal: Expr): Proof =
      forall_elim(eq_mp(core_definition(core("false")), p), goal)
    private def or_elim(p: Proof, left: Proof, right: Proof): Proof = {
      val (a, b) = binary(p.conclusion, "or")
      val (premise, goal) = binary(left.conclusion, "imp")
      require(premise == a && right.conclusion == imp(b, goal), "Disjunction branch mismatch")
      val encoded = eq_mp(applied(core_definition(core("or")), a, b), p)
      imp_elim(imp_elim(forall_elim(encoded, goal), left), right)
    }
    private def choose(predicate: Expr, witness: Expr, evidence: Proof): Proof = {
      val a = witness.typ
      val p = fresh(Arrow(a, Prop)); val x = fresh(a)
      val selected = apply(core("choice", List(a)), p)
      val statement = all(p, all(x, imp(apply(p, x), apply(p, selected))))
      val source = Source("OpenTheory", "1.4", "axiom-choice-1.8", "axiom-choice", "select", Nil)
      val rule = forall_elim(forall_elim(citation(source, statement), predicate), witness)
      imp_elim(rule, fit(evidence, apply(predicate, witness)))
    }
    private lazy val description_def: Proof = {
      val p = fresh(Arrow(alpha, Prop)); val x = fresh(alpha); val y = fresh(alpha)
      val singleton = lam(x, all(y, eq(apply(p, y), eq(y, x))))
      val body = lam(p, apply(core("choice", List(alpha)), singleton))
      retain(definition(Imported("HOL.The"), Constant(Description, List(alpha), Arrow(Arrow(alpha, Prop), alpha)), body))
    }
    private def native_if(p: Expr, x: Expr, y: Expr): Proof = {
      val a = x.typ
      val z = fresh(a); val w = fresh(a)
      val pt = eq(p, core("true")); val pf = eq(p, core("false"))
      def condition(value: Expr): Expr = both(imp(pt, eq(value, x)), imp(pf, eq(value, y)))
      val predicate = lam(z, condition(z))
      val uniqueness = all(z, all(w, imp(both(condition(z), condition(w)), eq(z, w))))
      def branch(right: Boolean): Proof = {
        val premise = if (right) pf else pt
        val other = if (right) pt else pf
        val value = if (right) y else x
        val contradiction = eq_mp(trans(sym(assume(pt)), assume(pf)), truth)
        val impossible = imp_intro(other, false_elim(contradiction, if (right) eq(y, x) else eq(x, y)))
        val trivial = imp_intro(premise, refl(value))
        val witness = if (right) and_intro(impossible, trivial) else and_intro(trivial, impossible)
        val pair = assume(both(condition(z), condition(w)))
        val first = imp_elim(and_select(and_select(pair, false), right), assume(premise))
        val second = imp_elim(and_select(and_select(pair, true), right), assume(premise))
        val unique = forall_intro(z, forall_intro(w,
          imp_intro(both(condition(z), condition(w)), trans(first, sym(second)))))
        return imp_intro(premise, and_intro(exists_intro(predicate, value, witness), unique))
      }
      val b = fresh(Prop)
      val cases = all(b, apply(apply(core("or"), eq(b, core("true"))), eq(b, core("false"))))
      val source = Source("Isabelle", "Isabelle2025-2", "HOL", "HOL.HOL", "HOL.True_or_False", Nil)
      val total_unique = or_elim(forall_elim(citation(source, cases), p), branch(false), branch(true))
      val chosen = apply(core("choice", List(a)), predicate)
      val q_chosen = exists_elim(and_select(total_unique, false), z,
        choose(predicate, z, assume(condition(z))))
      val unique = and_select(total_unique, true)
      require(unique.conclusion == uniqueness, "Conditional uniqueness mismatch")
      val single = eq(z, chosen)
      val forward = imp_elim(forall_elim(forall_elim(unique, z), chosen),
        and_intro(assume(condition(z)), q_chosen))
      val backward = eq_mp(app_rule(refl(predicate), sym(assume(single))), q_chosen)
      val characterization = forall_intro(z, antisym(backward, forward))
      val singleton = lam(w, all(z, eq(condition(z), eq(z, w))))
      val description_choice = apply(core("choice", List(a)), singleton)
      val its_characterization = choose(singleton, chosen, characterization)
      val chosen_eq = eq_mp(forall_elim(its_characterization, chosen), q_chosen)
      val definition = applied(if (a == alpha) description_def
        else inst_types(description_def, List(alpha -> a)), predicate)
      val conditional = applied(core_definition(core("if", List(a))), p, x, y)
      require(sides(chosen_eq)._2 == description_choice, "Description choice mismatch")
      trans(conditional, trans(chosen_eq, sym(definition)))
    }
    def native_definition(constant: Constant, body: Expr): Proof = constant match {
      case Constant(Core("and"), _, _) =>
        val p = fresh(Prop); val q = fresh(Prop)
        fit(abstract_rule(p, abstract_rule(q, and_church(p, q))), eq(constant, body))
      case Constant(Core("unique"), List(a), _) =>
        val p = fresh(Arrow(a, Prop))
        fit(abstract_rule(p, native_unique(p)), eq(constant, body))
      case Constant(Core("if"), List(a), _) =>
        val p = fresh(Prop); val x = fresh(a); val y = fresh(a)
        fit(abstract_rule(p, abstract_rule(x, abstract_rule(y, native_if(p, x, y)))), eq(constant, body))
      case _ => fit(core_definition(constant), eq(constant, body))
    }

    private def eta_normal(t: Expr, depth: Int = 0): Expr = {
      spend(depth)
      t match {
        case App(f, x, _) => apply(eta_normal(f, depth + 1), eta_normal(x, depth + 1))
        case Abs(a, b) =>
          val v = fresh(a)
          val body = eta_normal(open(b, v), depth + 1)
          body match {
            case App(f, x, _) if x == v && !occurs(v, f) => f
            case _ => lam(v, body)
          }
        case _ => t
      }
    }
    private def eta(t: Expr): Proof = {
      if (eta_normal(t) == t) refl(t)
      else t match {
        case App(f, x, _) => app_rule(eta(f), eta(x))
        case Abs(a, b) =>
          val v = fresh(a)
          val inner = eta(open(b, v))
          val congruence = abstract_rule(v, inner)
          sides(inner)._2 match {
            case App(f, x, _) if x == v && !occurs(v, f) =>
              // standard_names retains this checked consequence of the
              // explicit HOL function-extensionality profile.
              val source = Source("OpenTheory", "1.4", "axiom-extensionality-1.9",
                "axiom-extensionality", "eta", Nil)
              val parameter = fresh(f.typ)
              val scheme = all(parameter, eq(lam(v, apply(parameter, v)), parameter))
              trans(congruence, forall_elim(citation(source, scheme), f))
            case _ => congruence
          }
        case _ => refl(t)
      }
    }
    def fit(p: Proof, expected: Expr): Proof = {
      if (p.conclusion == expected) p
      else {
        val left = normal(p.conclusion); val right = normal(expected)
        require(eta_normal(left) == eta_normal(right), "Proof conclusion does not match the native proposition")
        val a = trans(beta(p.conclusion), eta(left))
        val b = trans(beta(expected), eta(right))
        eq_mp(trans(a, sym(b)), p)
      }
    }
    def publish(p: Proof): Unit = {
      require(p.hypotheses.isEmpty, "Undischarged hypotheses at proof export")
      writer.proof_export(p.key, p.conclusion, Nil)
    }
  }
}
