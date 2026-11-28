package isabelle.isabelle_bridge

import isabelle._

/** Structural sharing expectations and hostile dictionary programs. Expected
  * theorem meanings and provenance are checked independently by article readers. */
object Article_Sharing_Test {
  import Statement_Syntax._
  private val header = "6\nversion\n\"opentheory.extended.3\"\npragma\n"
  private def count(text: String, command: String): Int = text.linesIterator.count(_ == command)

  def measure(args: Array[String]): Unit = Command_Line.tool {
    val List(input, output, report) = args.toList: @unchecked
    val result = Article_Sharing.optimize(File.read(Path.explode(input)))
    File.write(Path.explode(output), result.text)
    File.write(Path.explode(report), JSON.Format(result.statistics.json) + "\n")
    println(JSON.Format(result.statistics.json))
  }

  def main(args: Array[String]): Unit = Command_Line.tool {
    val directory = Bridge_Tool.home + Path.explode("build/proof-sharing")
    Isabelle_System.make_directory(directory)
    def fixture(share: Boolean = true): Article_Writer.Writer = {
      val writer = new Article_Writer.Writer(3, share = share)
      val truth = core("true")
      val equation = app(app(core("eq", List(Prop)), truth), truth)
      for (_ <- 0 until 2) {
        val p = writer.proof_term("refl", truth)
        val q = writer.proof_term("refl", truth)
        val r = writer.proof_rule("trans", List(p, q))
        writer.proof_export(r, equation, Nil)
        writer.finish_proof()
      }
      for (index <- List(1, 0)) {
        val term = Abs(Prop, Abs(Prop, Bound(index, Prop)))
        val equation = app(app(core("eq", List(term.typ)), term), term)
        writer.proof_export(writer.proof_term("refl", term), equation, Nil)
        writer.finish_proof()
      }
      val p = Constant(Imported("Fixture.p"), Nil, Prop)
      val source = Source("Isabelle", "Isabelle2025-2", "Fixture", "Fixture.Sharing", "first", Nil)
      val first = writer.proof_citation(source, p)
      val second = writer.proof_citation(source.copy(theorem = "second"), p)
      writer.proof_export(first, p, Nil)
      // This citation must see the just-published theorem, unlike the two
      // preceding ones. Equal statements do not justify merging axiom calls.
      val checked = writer.proof_citation(source.copy(theorem = "checked"), p)
      writer.proof_export(second, p, Nil)
      writer.proof_export(checked, p, Nil)
      writer.finish_proof()
      writer
    }
    val writer = fixture()
    val baseline = fixture(share = false).result
    val shared = writer.result
    assert(shared == Article_Sharing.optimize(baseline).text, "streaming and offline compilation agree")
    assert(shared == writer.result, "repeated rendering is stable")
    assert(shared == fixture().result, "deterministic sharing and slot reuse")
    assert(count(shared, "refl") == 3, "share repeated proof steps across roots, preserve different binders")
    assert(count(shared, "trans") == 1)
    assert(count(shared, "axiom") == 3 && count(shared, "source") == 3 && count(shared, "thm") == 7)
    assert(writer.sharing.get.dictionary_final == 0, "all dictionary objects released at last use")
    assert(writer.sharing.get.proofs_reused >= 3)
    File.write(directory + Path.basic("fixture-baseline.art"), baseline)
    File.write(directory + Path.basic("fixture-shared.art"), shared)

    // References denote the object present at that point, including overwritten
    // input slots. A repeated syntax tree has a fresh identity only when needed.
    val rebinding = header + "\"a\"\n0\ndef\npop\n\"b\"\n0\ndef\npop\n0\nref\npragma\n"
    assert(Article_Sharing.optimize(rebinding).text.endsWith("\"b\"\npragma\n"))
    var refusals = 0
    def refused(body: => Unit): Unit = {
      assert(Exn.capture(body) match {
        case Exn.Exn(_: Article_Writer.Refusal) => true
        case _ => false
      }); refusals += 1
    }
    for (body <- List("pop\n", "99\nref\n", "0\nremove\n", "nil\nrefl\n", "unknown\n",
      "\"x\"\n", "\"x\"\n0\ndef\npop\n0\nremove\npop\n0\nref\n"))
      refused { Article_Sharing.optimize(header + body); () }
    refused { Article_Sharing.optimize(header.replace("extended.3", "extended.4")); () }
    refused { Article_Sharing.optimize(baseline, Article_Sharing.Limits(nodes = 1)); () }
    refused { Article_Sharing.optimize(baseline, Article_Sharing.Limits(dictionary = 1)); () }
    refused { Article_Sharing.optimize(baseline, Article_Sharing.Limits(output_bytes = 10)); () }
    refused { Article_Sharing.optimize(baseline, Article_Sharing.Limits(input_bytes = 10)); () }
    refused { Article_Sharing.optimize(baseline, Article_Sharing.Limits(tokens = 1)); () }
    refused { Article_Sharing.optimize(header + "\"a\"\n\"b\"\npop\npop\n", Article_Sharing.Limits(stack = 1)); () }
    refused { Article_Sharing.optimize(header.dropRight(1)); () }
    // Identical type creation shares its checked object, including across roots.
    val duplicate_type = header + ("\"a\"\nvarType\npragma\n" * 2)
    val type_shared = Article_Sharing.optimize(duplicate_type)
    assert(type_shared.statistics.types_reused == 1 && count(type_shared.text, "varType") == 1)
    // Dictionary indirection keeps the input stack shallow. Expanding a long
    // single-use list must still respect the output stack limit.
    val nested_list = header + "nil\n0\ndef\npop\n" + (1 to 100).map(i =>
      "\"item\"\n" + (i - 1) + "\nremove\ncons\n" + i + "\ndef\npop\n").mkString + "100\nremove\npragma\n"
    refused { Article_Sharing.optimize(nested_list, Article_Sharing.Limits(stack = 10)); () }
    assert(Article_Sharing.optimize(nested_list).statistics.dictionary_final == 0)
    // Many input keys with disjoint lifetimes must fit a small output dictionary.
    val sequential = header + (0 until 10000).map(i =>
      "\"v" + i + "\"\nvarType\n" + i + "\ndef\npop\n" + i + "\nremove\npop\n").mkString
    val short = Article_Sharing.optimize(sequential, Article_Sharing.Limits(dictionary = 2))
    assert(short.statistics.dictionary_peak <= 2 && short.statistics.dictionary_final == 0)
    // Independent pure steps repeated after a published root must share; input
    // dictionary numbers may be recycled without creating a false equality.
    assert(Article_Sharing.optimize(shared).text == shared, "sharing is idempotent")
    val random = new java.util.Random(1337)
    val replacements = Vector("unknown", "nil", "pop", "sym", "refl", "source", "def", "ref", "remove",
      "0", "65536", "\"mutation\"")
    val effects = Set("axiom", "thm", "defineConst", "defineTypeOp", "pragma", "overloadedConst",
      "defineInstance", "defineClass", "instance", "classRelation", "source")
    var accepted_mutations = 0
    var refused_mutations = 0
    for (_ <- 0 until 1000) {
      val lines = baseline.linesIterator.toArray
      lines(random.nextInt(lines.length)) = replacements(random.nextInt(replacements.size))
      val changed = lines.mkString("", "\n", "\n")
      Exn.capture(Article_Sharing.optimize(changed)) match {
        case Exn.Res(result) =>
          assert(result.statistics.dictionary_final == 0)
          assert(Article_Sharing.optimize(result.text).text == result.text)
          assert(changed.linesIterator.filter(effects).toList == result.text.linesIterator.filter(effects).toList,
            "mutation must preserve the order and multiplicity of observable effects")
          accepted_mutations += 1
        case Exn.Exn(_: Article_Writer.Refusal) => refused_mutations += 1
        case Exn.Exn(ex) => throw ex
      }
    }
    assert(accepted_mutations > 0 && refused_mutations > 0)
    File.write(directory + Path.basic("structural.json"), JSON.Format(JSON.Object(
      "refusals" -> refusals, "deterministic" -> true, "idempotent" -> true,
      "accepted_mutations" -> accepted_mutations, "refused_mutations" -> refused_mutations,
      "baseline_bytes" -> baseline.getBytes(java.nio.charset.StandardCharsets.UTF_8).length,
      "shared_bytes" -> shared.getBytes(java.nio.charset.StandardCharsets.UTF_8).length,
      "sharing" -> writer.sharing.get.json)) + "\n")
    println("Article sharing: proof/type/term identity, scope, provenance, liveness and " + refusals + " refusals passed")
  }
}
