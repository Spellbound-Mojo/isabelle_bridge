package isabelle.isabelle_bridge

import isabelle._
import scala.collection.mutable
import java.nio.charset.StandardCharsets.UTF_8

/** D7 for the private writer's instruction stream. This is a typed symbolic
  * stack, not a theorem checker. The receiving kernel still checks every rule.
  * First computations and observable effects retain their original order. */
private[isabelle_bridge] object Article_Sharing {
  case class Limits(nodes: Int = 8000000, tokens: Int = 200000000,
    input_bytes: Int = 536870912, output_bytes: Int = 268435456,
    dictionary: Int = 65536, stack: Int = 65536) {
    require(nodes > 0 && tokens > 0 && input_bytes > 0 && output_bytes > 0 && dictionary > 0 && stack > 0)
  }
  case class Statistics(input_bytes: Int, output_bytes: Int, operations: Int,
    types_reused: Int, terms_reused: Int, proofs_reused: Int,
    dictionary_peak: Int, dictionary_final: Int) {
    def json: JSON.T = JSON.Object("input_bytes" -> input_bytes, "output_bytes" -> output_bytes,
      "operations" -> operations, "types_reused" -> types_reused,
      "terms_reused" -> terms_reused, "proofs_reused" -> proofs_reused,
      "dictionary_peak" -> dictionary_peak, "dictionary_final" -> dictionary_final)
  }
  case class Result(text: String, statistics: Statistics)
  private case class Value(kind: Char, literal: String = "")
  private case class Key(command: String, arguments: Vector[Int], epoch: Int)
  private case class Operation(command: String, arguments: Vector[Int], outputs: Vector[Int])
  private def refuse(message: String): Nothing = throw new Article_Writer.Refusal("Article sharing: " + message)
  private val header = "6\nversion\n\"opentheory.extended.3\"\npragma\n"
  private val signatures = Map(
    "nil" -> ("", "L"), "cons" -> ("*L", "L"),
    "typeOp" -> ("Q", "O"), "opType" -> ("OL", "Y"), "varType" -> ("Q", "Y"),
    "const" -> ("Q", "C"), "constTerm" -> ("CY", "T"), "var" -> ("QY", "V"),
    "varTerm" -> ("V", "T"), "appTerm" -> ("TT", "T"), "absTerm" -> ("VT", "T"),
    "refl" -> ("T", "H"), "assume" -> ("T", "H"), "betaConv" -> ("T", "H"),
    "absThm" -> ("VH", "H"), "appThm" -> ("HH", "H"), "eqMp" -> ("HH", "H"),
    "deductAntisym" -> ("HH", "H"), "trans" -> ("HH", "H"), "proveHyp" -> ("HH", "H"),
    "subst" -> ("LH", "H"), "sym" -> ("H", "H"), "axiom" -> ("LT", "H"),
    "thm" -> ("HLT", ""), "defineConst" -> ("QT", "CH"),
    "defineTypeOp" -> ("QQQLH", "OCCHH"), "pragma" -> ("*", ""),
    "sortedVarType" -> ("QL", "Y"), "overloadedConst" -> ("QY", "C"),
    "defineInstance" -> ("CLT", "H"), "defineClass" -> ("QLLT", "C"),
    "instance" -> ("OLQH", ""), "classRelation" -> ("QQH", ""),
    "ofClass" -> ("YQ", "H"), "definitionThm" -> ("C", "H"), "source" -> ("L", ""))
  // These calls have declaration/provenance/publication effects, even if their
  // results are equal. In particular axiom may find a newly published proof.
  private val effects = Set("axiom", "thm", "defineConst", "defineTypeOp", "pragma",
    "overloadedConst", "defineInstance", "defineClass", "instance", "classRelation", "source")
  // Visible class/definition evidence can change as the theory grows. These
  // nodes include that state in their identity; ordinary proof rules use the
  // identities of their actual premises, never merely their propositions.
  private val inline_commands = Set("nil", "const", "typeOp")
  private val number_token = java.util.regex.Pattern.compile("0|[1-9][0-9]*")
  private val contextual = Set("ofClass", "definitionThm", "sortedVarType")

  /** Records each writer token once, without keeping an intermediate article.
    * Rendering uses fresh lifetime state, so snapshots do not consume the DAG. */
  final class Recorder(limits: Limits = Limits()) {
    private val header_tokens = header.linesIterator.toVector
    private var header_position = 0
    private var input_bytes = 0
    private val values = mutable.ArrayBuffer.empty[Value]
    private val operations = mutable.ArrayBuffer.empty[Operation]
    private val interned = mutable.HashMap.empty[Key, Int]
    private val literals = mutable.HashMap.empty[String, Int]
    private val stack = mutable.ArrayBuffer.empty[Int]
    private val dictionary = mutable.HashMap.empty[Int, Int]
    private var epoch = 0
    private var tokens = 0
    private var types_reused = 0; private var terms_reused = 0; private var proofs_reused = 0
    private def value(kind: Char, literal: String = ""): Int = {
      if (values.size >= limits.nodes) refuse("node limit")
      val id = values.size; values += Value(kind, literal); id
    }
    private def push(id: Int): Unit = {
      if (stack.size >= limits.stack) refuse("stack limit")
      stack += id
    }
    private def take(kinds: String): Vector[Int] = {
      if (stack.size < kinds.length) refuse("stack underflow")
      val result = stack.takeRight(kinds.length).toVector
      for ((id, kind) <- result.zip(kinds) if kind != '*' && values(id).kind != kind)
        refuse("object kind mismatch")
      stack.dropRightInPlace(kinds.length)
      result
    }
    private def number(id: Int): Int = {
      try values(id).literal.toInt
      catch { case _: NumberFormatException => refuse("dictionary key overflow") }
    }
    def add(token: String): Unit = {
      if (token.length >= limits.input_bytes) refuse("input byte limit")
      val bytes = token.getBytes(UTF_8).length + 1
      if (bytes > limits.input_bytes - input_bytes)
        refuse("input byte limit (values=" + values.size + ", operations=" + operations.size + ")")
      input_bytes += bytes
      if (header_position < header_tokens.size) {
        if (token != header_tokens(header_position)) refuse("expected the version-3 writer header")
        header_position += 1
        return
      }

      tokens += 1
      if (tokens > limits.tokens) refuse("token limit (" + values.size + " values, " + operations.size + " operations)")
      if (number_token.matcher(token).matches())
        push(literals.getOrElseUpdate(token, value('N', token)))
      else if (token.startsWith("\"")) {
        if (!token.matches("\"(?:[^\"\\\\\\p{Cntrl}]|\\\\[.\"\\\\])*\"")) refuse("malformed name")
        push(literals.getOrElseUpdate(token, value('Q', token)))
      }
      else token match {
        case "pop" => take("*")
        case "def" =>
          val args = take("*N"); dictionary(number(args(1))) = args(0); push(args(0))
        case "ref" | "remove" =>
          val key = number(take("N").head)
          push(dictionary.getOrElse(key, refuse("undefined dictionary key")))
          if (token == "remove") dictionary -= key
        case _ =>
          val (inputs, outputs) = signatures.getOrElse(token, refuse("unknown command " + token))
          val arguments = take(inputs)
          val key = Key(token, arguments, if (contextual(token)) epoch else 0)
          val existing = if (effects(token)) None else interned.get(key)
          existing match {
            case Some(id) =>
              values(id).kind match {
                case 'Y' => types_reused += 1
                case 'T' => terms_reused += 1
                case 'H' => proofs_reused += 1
                case _ => ()
              }
              push(id)
            case None =>
              val results = outputs.map(kind => value(kind)).toVector
              operations += Operation(token, arguments, results)
              results.foreach(push)
              if (effects(token)) epoch += 1
              else interned(key) = results.head
          }
      }
    }
    def result: Result = {
      if (header_position != header_tokens.size) refuse("incomplete version-3 writer header")
      if (stack.nonEmpty) refuse("unconsumed output stack")

      // SSA uses are counted after common-subexpression elimination. Computing
      // every remaining operation in original order also preserves implicit
      // opType/constTerm declarations and unused membership validation calls.
      val references = Array.fill(values.size)(0)
      val producers = Array.fill(values.size)(-1)
      for ((op, index) <- operations.zipWithIndex) {
        op.outputs.foreach(id => producers(id) = index)
        op.arguments.foreach(id => references(id) += 1)
      }
      // Names, symbol wrappers and empty lists cost less inline than in the
      // dictionary. A single-use cons cell can be built at its use as well:
      // these operations neither inspect nor change the receiving theory.
      val inlined = Array.fill(values.size)(false)
      for (op <- operations if inline_commands(op.command) ||
          op.command == "cons" && references(op.outputs.head) <= 1)
        inlined(op.outputs.head) = true
      val remaining = Array.fill(values.size)(0)
      def inputs(arguments: Vector[Int])(consume: Int => Unit): Unit = {
        val pending = mutable.Stack.from(arguments.reverse)
        while (pending.nonEmpty) {
          val id = pending.pop()
          if (inlined(id)) operations(producers(id)).arguments.reverse.foreach(pending.push)
          else consume(id)
        }
      }
      for (op <- operations if op.outputs.isEmpty || !inlined(op.outputs.head))
        inputs(op.arguments)(id => remaining(id) += 1)
      val slots = Array.fill(values.size)(-1)
      val free = mutable.Stack.empty[Int]
      var next = 0; var live = 0; var peak = 0
      val output = new StringBuilder(header)
      var output_bytes = header.getBytes(UTF_8).length
      if (output_bytes > limits.output_bytes) refuse("output byte limit")
      var output_stack = 0
      def emit(token: String): Unit = {
        val size = token.getBytes(UTF_8).length + 1
        if (size > limits.output_bytes - output_bytes) refuse("output byte limit")
        output_stack += (token match {
          case "pop" | "def" => -1
          case "ref" | "remove" => 0
          case _ => signatures.get(token).map { case (in, out) => out.length - in.length }.getOrElse(1)
        })
        if (output_stack < 0) refuse("internal output stack underflow")
        if (output_stack > limits.stack) refuse("output stack limit")
        output.append(token).append('\n'); output_bytes += size
      }
      def reference(id: Int): Unit = {
        val v = values(id)
        remaining(id) -= 1
        if (v.literal.nonEmpty) emit(v.literal)
        else {
          val slot = slots(id)
          if (slot < 0) refuse("internal value lifetime")
          emit(slot.toString)
          if (remaining(id) == 0) {
            emit("remove"); slots(id) = -1; live -= 1; free.push(slot)
          }
          else emit("ref")
        }
      }
      def argument(id: Int): Unit = {
        // Negative entries denote a delayed inline command, so deeply nested
        // article lists never recurse on the JVM stack.
        val pending = mutable.Stack(id)
        while (pending.nonEmpty) {
          val item = pending.pop()
          if (item < 0) emit(operations(-item - 1).command)
          else if (inlined(item)) {
            val index = producers(item)
            pending.push(-index - 1)
            operations(index).arguments.reverse.foreach(pending.push)
          }
          else reference(item)
        }
      }
      for (op <- operations if op.outputs.isEmpty || !inlined(op.outputs.head)) {
        op.arguments.foreach(argument)
        emit(op.command)
        // Several declaration commands return multiple objects, topmost last.
        for (id <- op.outputs.reverse) {
          if (remaining(id) > 0) {
            if (live >= limits.dictionary) refuse("dictionary limit")
            val slot = if (free.nonEmpty) free.pop() else { val n = next; next += 1; n }
            slots(id) = slot; live += 1; peak = peak.max(live)
            emit(slot.toString); emit("def")
          }
          emit("pop")
        }
      }
      if (live != 0) refuse("internal dictionary lifetime")
      if (output_stack != 0) refuse("internal unconsumed output stack")
      Result(output.toString, Statistics(input_bytes, output_bytes, operations.size,
        types_reused, terms_reused, proofs_reused, peak, live))
    }
  }

  /** Offline adapter used to compare the recorder with an existing article. */
  def optimize(text: String, limits: Limits = Limits()): Result = {
    if (text.length > limits.input_bytes) refuse("input byte limit")
    if (!text.endsWith("\n")) refuse("unterminated writer token")
    val recorder = new Recorder(limits)
    text.linesIterator.foreach(recorder.add)
    recorder.result
  }
}
