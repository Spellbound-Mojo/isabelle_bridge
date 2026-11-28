package isabelle.isabelle_bridge

import isabelle._
import scala.collection.mutable

/** Definitions R-1 and R-2. Produces syntax for the future article writer. */
private[isabelle_bridge] object Translate {
  import Statement_Syntax._

  class Refusal(message: String) extends RuntimeException(message)
  private def refuse(message: String): Nothing = throw new Refusal(message)

  case class Signature(types: Map[String, Export_Theory.Type],
    constants: Map[String, Export_Theory.Const], classes: Set[String])

  object Signature {
    def from_theories(theories: List[Export_Theory.Theory]): Signature = {
      def unique[A](entries: List[(String, A)]): Map[String, A] = {
        val result = mutable.Map.empty[String, A]
        for ((name, content) <- entries) {
          if (result.get(name).exists(_ != content)) refuse("Conflicting declaration " + name)
          result(name) = content
        }
        result.toMap
      }
      Signature(unique(theories.flatMap(_.types).map(e => e.name -> e.the_content)),
        unique(theories.flatMap(_.consts).map(e => e.name -> e.the_content)),
        theories.flatMap(_.classes).map(_.name).toSet)
    }
  }

  private val logical_names = Map(
    "Pure.eq" -> "eq", "HOL.eq" -> "eq", "Pure.imp" -> "imp", "HOL.implies" -> "imp",
    "Pure.all" -> "forall", "HOL.All" -> "forall", "HOL.True" -> "true",
    "HOL.False" -> "false", "HOL.conj" -> "and", "HOL.disj" -> "or", "HOL.Not" -> "not",
    "HOL.Ex" -> "exists", "HOL.Ex1" -> "unique", "HOL.If" -> "if",
    "Hilbert_Choice.Eps" -> "choice", "Pure.type" -> "type")

  class Translator(signature: Signature, max_nodes: Int = 200000, max_depth: Int = 512) {
    require(max_nodes > 0 && max_depth > 0)

    private class State(declared_types: Option[Map[String, Term.Sort]] = None,
      fresh: Option[Typ => Free] = None) {
      var remaining = max_nodes
      val types = mutable.LinkedHashMap.empty[Variable, Type_Variable]
      val source_sorts = mutable.Map.empty[Variable, Set[String]]
      val variables = mutable.LinkedHashMap.empty[Term.Term, Free]
      val builder = new Builder(spend)
      private def variable(t: Term.Term, ty: Typ): Free =
        variables.getOrElseUpdate(t, fresh.map(_(ty)).getOrElse(Free(variables.size, ty)))

      def spend(depth: Int): Unit = {
        remaining -= 1
        if (remaining < 0) refuse("Translation resource limit exceeded: work quota " + max_nodes)
        if (depth > max_depth) refuse("Translation resource limit exceeded: depth " + depth)
      }

      def sort(classes: Term.Sort): List[String] = {
        for (c <- classes) {
          spend(0)
          if (!signature.classes(c)) refuse("Unknown class " + c)
        }
        classes.filterNot(_ == "HOL.type").distinct.sorted
      }

      def type_variable(v: Variable, s: Term.Sort): Type_Variable = {
        if (v.index.exists(_ < 0)) refuse("Negative schematic type index")
        if (v.index.isEmpty && declared_types.exists(m => !m.contains(v.name)))
          refuse("Unlisted type variable " + v.name)
        if (v.index.isEmpty && declared_types.exists(m => m(v.name).toSet != s.toSet))
          refuse("Type variable sort disagrees with export header: " + v.name)
        source_sorts.get(v) match {
          case Some(previous) if previous != s.toSet => refuse("Inconsistent sort for " + v.name)
          case _ => source_sorts(v) = s.toSet
        }
        val result = Type_Variable(v, sort(s))
        types.getOrElseUpdate(v, result)
      }

      def instantiate(t: Term.Typ, environment: Map[String, Term.Typ], depth: Int): Term.Typ = {
        spend(depth)
        t match {
          case Term.TFree(name, _) =>
            environment.getOrElse(name, refuse("Unbound declaration type parameter " + name))
          case Term.Type(name, args) =>
            Term.Type(name, args.map(instantiate(_, environment, depth + 1)))
          case _ => refuse("Schematic type in a declaration scheme")
        }
      }

      def expand(t: Term.Typ, depth: Int): Term.Typ = {
        spend(depth)
        t match {
          case Term.Type("dummy", _) => refuse("Unresolved dummy type")
          case Term.Type(name, args) =>
            val decl = signature.types.getOrElse(name, refuse("Unknown type constructor " + name))
            if (args.size != decl.args.size) refuse("Type constructor arity: " + name)
            val expanded = args.map(expand(_, depth + 1))
            decl.abbrev match {
              case Some(body) => expand(instantiate(body, decl.args.zip(expanded).toMap, depth + 1), depth + 1)
              case None => Term.Type(name, expanded)
            }
          case Term.TFree(n, s) => type_variable(Variable(n), s); t
          case Term.TVar(n, s) => type_variable(Variable(n.name, Some(n.index)), s); t
        }
      }

      private def target_type(t: Term.Typ): Typ = t match {
        case Term.Type("HOL.bool" | "prop", Nil) => Prop
        case Term.Type("fun", List(a, b)) => Arrow(target_type(a), target_type(b))
        case Term.Type("itself", List(a)) => Itself(target_type(a))
        case Term.Type(name, args) => Type_Constant(name, args.map(target_type))
        case Term.TFree(n, s) => type_variable(Variable(n), s)
        case Term.TVar(n, s) => type_variable(Variable(n.name, Some(n.index)), s)
      }

      def typ(t: Term.Typ, depth: Int = 0): Typ = target_type(expand(t, depth))

      def reconstruct_type(t: Term.Typ, depth: Int = 0): Term.Typ = {
        spend(depth)
        t match {
          case Term.Type("dummy", Nil) => Term.Type("HOL.bool")
          case Term.Type("dummy", _) => refuse("Malformed erased proof type")
          case Term.Type(n, ts) => Term.Type(n, ts.map(reconstruct_type(_, depth + 1)))
          case _ => t
        }
      }

      def constant(c: Term.Const, depth: Int, proof_body: Boolean): (Term.Typ, Expr) = {
        if (c.name == "Pure.dummy_pattern") {
          if (!proof_body) refuse("Unresolved dummy pattern")
          if (c.typargs.size != 1) refuse("Malformed erased proof term")
          val source_type = expand(c.typargs.head, depth + 1)
          val ty = target_type(source_type)
          return (source_type, builder.apply(core("choice", List(ty)), Abs(ty, core("true"))))
        }
        val decl = signature.constants.getOrElse(c.name, refuse("Unknown constant " + c.name))
        if (decl.typargs.size != c.typargs.size || decl.typargs.distinct.size != decl.typargs.size)
          refuse("Constant type argument arity: " + c.name)
        val arguments = c.typargs.map(expand(_, depth + 1))
        val source_type = expand(instantiate(decl.typ, decl.typargs.zip(arguments).toMap, depth + 1), depth + 1)
        val target_arguments = arguments.map(target_type)
        val target = if (c.name == "HOL.Trueprop") Abs(Prop, Bound(0, Prop))
          else if (c.name == "HOL.The") Constant(Description, target_arguments, target_type(source_type))
          else logical_names.get(c.name) match {
            case Some(name) => core(name, target_arguments)
            case None => Constant(Imported(c.name), target_arguments, target_type(source_type))
          }
        if (target.typ != target_type(source_type)) refuse("Logical constant signature mismatch: " + c.name)
        (source_type, target)
      }

      def term(t: Term.Term, bound: List[Term.Typ], args: Map[String, Term.Typ],
        depth: Int, proof_body: Boolean = false): (Term.Typ, Expr) = {
        spend(depth)
        t match {
          case c: Term.Const => constant(c, depth, proof_body)
          case Term.Free(name, ty) =>
            val expected = args.getOrElse(name, refuse("Unlisted free variable " + name))
            val source_type = expand(ty, depth + 1)
            if (source_type != expand(expected, depth + 1)) refuse("Free variable type mismatch: " + name)
            (source_type, variable(t, target_type(source_type)))
          case Term.Var(name, ty) =>
            if (name.index < 0) refuse("Negative schematic term index")
            val source_type = expand(ty, depth + 1)
            (source_type, variable(t, target_type(source_type)))
          case Term.Bound(i) =>
            if (i < 0 || i >= bound.size) refuse("Loose de Bruijn index " + i)
            (bound(i), Bound(i, target_type(bound(i))))
          case Term.Abs(_, ty, body) =>
            val source_type = expand(ty, depth + 1)
            val (body_type, result) = term(body, source_type :: bound, args, depth + 1, proof_body)
            (Term.Type("fun", List(source_type, body_type)), Abs(target_type(source_type), result))
          case Term.App(f, x) =>
            val (ft, function) = term(f, bound, args, depth + 1, proof_body)
            val (xt, argument) = term(x, bound, args, depth + 1, proof_body)
            ft match {
              case Term.Type("fun", List(domain, range)) if domain == xt =>
                (range, builder.apply(function, argument))
              case _ => refuse("Ill-typed Isabelle application")
            }
          case Term.OFCLASS(ty, cls) =>
            if (!signature.classes(cls)) refuse("Unknown class " + cls)
            val target = typ(ty, depth + 1)
            (Term.Type("prop"), builder.apply(class_predicate(cls, target), core("type", List(target))))
        }
      }
    }

    def typ(t: Term.Typ): Typ = new State().typ(t)

    /** A proof box shares free-variable identities across all of its terms.
      * Bound proof parameters become fresh article variables; lambda binders
      * retain de Bruijn indices, including beneath nested abstractions.
      */
    class Proof_Scope(prop: Export_Theory.Prop, fresh: Typ => Free) {
      private val state = new State(Some(prop.typargs.toMap), Some(fresh))
      private val args = prop.args.toMap
      private val expressions = mutable.Map.empty[(Term.Term, List[(Term.Typ, Free)], Boolean), Expr]
      require(args.size == prop.args.size, "Duplicate proof parameter")
      prop.typargs.foreach { case (n, s) => state.typ(Term.TFree(n, s)) }
      prop.args.foreach { case (_, t) => state.typ(t) }
      def typ(t: Term.Typ): Typ = state.typ(t)
      def native_type(t: Term.Typ): Term.Typ = state.reconstruct_type(t)
      def body_type(t: Term.Typ): Typ = state.typ(native_type(t))
      def variables: List[Free] = state.variables.values.toList
      def parameter(name: String, ty: Term.Typ): Free =
        expression(Term.Free(name, ty)).asInstanceOf[Free]
      def expression(t: Term.Term, bound: List[(Term.Typ, Free)] = Nil): Expr =
        translate(t, bound, proof_body = false)
      def body_expression(t: Term.Term, bound: List[(Term.Typ, Free)] = Nil): Expr =
        translate(t, bound, proof_body = true)
      private def translate(t: Term.Term, bound: List[(Term.Typ, Free)], proof_body: Boolean): Expr = {
        state.spend(0)
        val key = (t, bound, proof_body)
        expressions.get(key) match {
          case Some(result) => result
          case None =>
            val result = translate_checked(t, bound, proof_body)
            if (expressions.size < 100000) expressions(key) = result
            result
        }
      }
      private def translate_checked(t: Term.Term, bound: List[(Term.Typ, Free)], proof_body: Boolean): Expr = {
        // Exported proof references may omit Free types already in the box
        // header. Restore only those declared names, never guess a type.
        def explicit(t: Term.Term, depth: Int = 0): Term.Term = {
          state.spend(depth)
          def ty(a: Term.Typ): Term.Typ =
            if (proof_body) state.reconstruct_type(a, depth + 1) else a
          t match {
            case Term.Free(n, Term.Type("dummy", Nil)) =>
              Term.Free(n, args.getOrElse(n, refuse("Unlisted proof variable " + n)))
            case Term.Free(n, a) => Term.Free(n, ty(a))
            case Term.Var(n, a) => Term.Var(n, ty(a))
            case Term.Const(n, ts) => Term.Const(n, ts.map(ty))
            case Term.OFCLASS(a, c) => Term.OFCLASS(ty(a), c)
            case Term.Abs(n, a, b) => Term.Abs(n, ty(a), explicit(b, depth + 1))
            case Term.App(f, x) => Term.App(explicit(f, depth + 1), explicit(x, depth + 1))
            case _ => t
          }
        }
        val bound_types = bound.map(b => if (proof_body) native_type(b._1) else b._1)
        val result = state.term(explicit(t), bound_types, args, 0, proof_body)._2
        def open(t: Expr, level: Int = 0): Expr = {
          state.spend(level)
          t match {
            case Bound(i, a) if i >= level =>
              val v = bound(i - level)._2
              if (v.typ != a) refuse("Proof binder type mismatch")
              v
            case Abs(a, b) => Abs(a, open(b, level + 1))
            case App(f, x, _) => state.builder.apply(open(f, level), open(x, level))
            case _ => t
          }
        }
        open(result)
      }
    }

    def expression(t: Term.Term): Expr = {
      val state = new State()
      val result = state.term(t, Nil, Map.empty, 0)._2
      if (state.variables.nonEmpty) refuse("Unclosed declaration expression")
      result
    }

    def definition(equation: Definition_Plan.Equation): Expr = {
      val prop = equation.prop
      val state = new State(Some(prop.typargs.toMap))
      prop.typargs.foreach { case (n, s) => state.typ(Term.TFree(n, s)) }
      val (_, rhs) = state.term(equation.rhs, Nil, prop.args.toMap, 0)
      val arguments = equation.arguments.map(state.term(_, Nil, prop.args.toMap, 0)._2)
      val binders = equation.arguments.zip(arguments).map {
        case (_, v: Free) => Some(v)
        // Locale predicates encode a type parameter as TYPE. Definition Y-8
        // interprets that witness argument by an unused itself binder.
        case (Term.Const("Pure.type", List(_)), Constant(Core("type"), _, _)) => None
        case (argument, _) => refuse("Definition argument is not a free variable or TYPE witness at " +
          equation.definition.name + ": " + argument)
      }
      val variables = binders.flatten
      if (variables.distinct.size != variables.size ||
        state.variables.values.exists(v => !variables.contains(v)))
        refuse("Definition has repeated arguments or additional free variables")
      val result = binders.zip(arguments).reverse.foldLeft(rhs) {
        case (body, (Some(v), _)) => Abs(v.typ, state.builder.abstract_free(body, v))
        case (body, (None, witness)) => Abs(witness.typ, state.builder.shift(body, 1))
      }
      val expected = state.term(equation.head, Nil, prop.args.toMap, 0)._2.typ
      if (result.typ != expected) refuse("Translated definition has the wrong type")
      if (arguments.foldLeft(result)((f, x) => state.builder.apply(f, x)) != rhs)
        refuse("Translated definition does not reproduce its native equation")
      result
    }

    def proposition(prop: Export_Theory.Prop): Formula = {
      if (prop.typargs.map(_._1).distinct.size != prop.typargs.size)
        refuse("Duplicate type parameter in export header")
      if (prop.args.map(_._1).distinct.size != prop.args.size)
        refuse("Duplicate term parameter in export header")
      val state = new State(Some(prop.typargs.toMap))
      prop.typargs.foreach { case (n, s) => state.typ(Term.TFree(n, s)) }
      prop.args.foreach { case (_, ty) => state.typ(ty) }
      val (source_type, translated) = state.term(prop.term, Nil, prop.args.toMap, 0)
      if (source_type != Term.Type("prop")) refuse("Expected an Isabelle proposition")
      if (state.variables.size > max_depth) refuse("Too many generalized variables")
      val closed = state.variables.values.toList.reverse.foldLeft(translated) { (body, variable) =>
        state.builder.apply(core("forall", List(variable.typ)),
          Abs(variable.typ, state.builder.abstract_free(body, variable)))
      }
      Formula(state.types.values.toList, closed)
    }

    def theorem(session: String, theory: String, entity: Export_Theory.Entity[Export_Theory.Thm]): Statement = {
      val content = entity.the_content
      val formula = proposition(content.prop)
      def needs_description(t: Expr): Boolean = t match {
        case Constant(Description, _, _) => true
        case Abs(_, body) => needs_description(body)
        case App(f, x, _) => needs_description(f) || needs_description(x)
        case _ => false
      }
      val definitions =
        if (needs_description(formula.term)) List(description_definition(new State().builder)) else Nil
      Statement(Source("Isabelle", Isabelle_System.getenv("ISABELLE_NAME"), session, theory,
        entity.name, entity.pos), formula, content.deps, definitions)
    }
  }
}
