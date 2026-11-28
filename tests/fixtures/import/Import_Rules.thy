theory Import_Rules
  imports Import_Mappings
begin

ML \<open>
val ctxt = \<^context>;
val directory = Resources.master_directory \<^theory>;
fun article name = File.read (directory + Path.basic (name ^ ".art"));
fun assert b message = if b then () else error message;
val checked_count = Unsynchronized.ref 0;
fun check name expected =
  let
    val results = OpenTheory_Article.read ctxt (article name) handle ERROR msg => error (name ^ ": " ^ msg);
    val _ = assert (length results = length expected) (name ^ ": export count");
    val _ = List.app (fn (th, (prop, hyps)) =>
      (assert (Thm.prop_of th aconv prop) (name ^ ": wrong conclusion: " ^ ML_Syntax.print_term (Thm.prop_of th) ^ " expected " ^ ML_Syntax.print_term prop);
       assert (eq_set (op aconv) (Thm.hyps_of th, hyps)) (name ^ ": wrong hypotheses");
       assert (null (Thm_Deps.all_oracles [th])) (name ^ ": oracle dependency"))) (results ~~ expected);
  in checked_count := !checked_count + length results; writeln (name ^ ": " ^ string_of_int (length results) ^ " exact checked sequents") end;

val _ = check "truth" [(\<^prop>\<open>True\<close>, [])];
val redex = Abs ("x", HOLogic.boolT, Bound 0) $ Free ("ot_79", HOLogic.boolT);
fun eqp (a, b) = HOLogic.mk_Trueprop (HOLogic.mk_eq (a, b));
val _ = check "mapped_refl" [(@{prop "(ot_6c31::bool) = ot_6c31"}, [])];
val base = [
  (\<^prop>\<open>(ot_78::bool) = ot_78\<close>, []),
  (eqp (redex, Free ("ot_79", HOLogic.boolT)), []),
  (\<^prop>\<open>(\<lambda>x::bool. x) = (\<lambda>x. x)\<close>, []),
  (eqp (redex, redex), []),
  (\<^prop>\<open>ot_78\<close>, [\<^prop>\<open>ot_78\<close>]),
  (\<^prop>\<open>(ot_78::bool) = ot_79\<close>, [\<^prop>\<open>ot_78\<close>, \<^prop>\<open>ot_79\<close>])];
val _ = check "rules_v5" base;
val _ = check "rules_v6" (base @ [
  (eqp (Free ("ot_79", HOLogic.boolT), redex), []),
  (eqp (redex, redex), []),
  (\<^prop>\<open>(ot_78::bool) = ot_78\<close>, [])]);
val _ = check "substitution" [
  (\<^prop>\<open>(\<lambda>z::bool. ot_79::bool) = (\<lambda>z::bool. ot_79)\<close>, []),
  (\<^prop>\<open>(ot_79::bool) = ot_78\<close>, [\<^prop>\<open>(ot_79::bool) = ot_78\<close>])];
val _ = check "reused_open" [(@{prop ot_70}, [@{prop ot_70}]), (@{prop ot_70}, [@{prop ot_70}])];
val _ = check "evidence" [(\<^prop>\<open>True\<close>, [])];
val _ = check "definition" [(\<^prop>\<open>(id::'ot_41 \<Rightarrow> 'ot_41) = (\<lambda>x. x)\<close>, [])];
val _ = check "specification" [(\<^prop>\<open>(id::bool \<Rightarrow> bool) = (\<lambda>x. x)\<close>, [])];
val predicate = Abs ("p", HOLogic.boolT, Bound 0);
val rep_abs = \<^term>\<open>\<lambda>r. Rep_unit (Abs_unit r) = r\<close>;
val _ = check "typedef_v6" [
  (\<^prop>\<open>(\<lambda>a. Abs_unit (Rep_unit a)) = (\<lambda>a::unit. a)\<close>, []),
  (eqp (rep_abs, Abs ("r", HOLogic.boolT, predicate $ Bound 0)), [])];
val _ = check "typedef_v5" [
  (\<^prop>\<open>Abs_unit (Rep_unit ot_61) = ot_61\<close>, []),
  (eqp (predicate $ Free ("ot_72", HOLogic.boolT), \<^term>\<open>Rep_unit (Abs_unit ot_72) = ot_72\<close>), [])];
\<close>

ML \<open>
val foundation = OpenTheory_Article.read ctxt (article "bool-def");
val equations = @{thms ot_true ot_and ot_imp ot_all
  ot_false ot_or ot_exists ot_not ot_unique ot_cond};
fun equation_matches th expected =
  (case try (fn () => Thm.instantiate (Thm.match (Thm.cprop_of expected, Thm.cprop_of th)) expected) () of
    SOME proof => Thm.prop_of proof aconv Thm.prop_of th | NONE => false);
val _ = assert (length foundation = 10 andalso forall (fn th =>
  null (Thm.hyps_of th) andalso exists (equation_matches th) equations) foundation)
  "pinned bool-def equations differ from HOL";
val _ = checked_count := !checked_count + 10;
\<close>

ML_file \<open>import_negative.ML\<close>

opentheory_article "evidence.art"
lemma published: True by (fact ot_import_1)

ML \<open>
val _ = File.write (Path.explode "$ISABELLE_BRIDGE_HOME/build/import/results.json")
  ("{\"checked_sequents\":" ^ string_of_int (!checked_count) ^
   ",\"refusals\":" ^ string_of_int (length refusal_files + 5) ^
   ",\"mutations_accepted\":" ^ string_of_int (!accepted) ^
   ",\"mutations_refused\":" ^ string_of_int (!rejected) ^ "}\n");
\<close>

end
