theory Import_Declarations
  imports Import_Locale_Mappings
begin

ML \<open>
fun declaration_article name = File.read
  (Resources.master_directory \<^theory> + Path.basic (name ^ ".art"));
fun declaration_assert b message = if b then () else error message;
val declaration_refusals = Unsynchronized.ref 0;
fun declaration_refuse expected f =
  (case Exn.capture f () of
    Exn.Exn (ERROR message) =>
      (declaration_assert (String.isSubstring expected message) message;
       declaration_refusals := !declaration_refusals + 1)
  | Exn.Exn exn => Exn.reraise exn
  | Exn.Res _ => error ("expected refusal: " ^ expected));

val original = Named_Target.theory_init \<^theory>;
val _ = declaration_refuse "unknown article command" (fn () =>
  OpenTheory_Article.replay true original (declaration_article "new_definition_late"));
val _ = declaration_assert
  (not (Sign.declared_const \<^theory> "Import_Declarations.ot_def_353a46726573682f383a6964656e74697479"))
  "failed import published a definition";
val (_, collision_theory) = Sign.declare_const_global
  ((Binding.name "ot_def_353a46726573682f383a6964656e74697479", HOLogic.boolT), NoSyn) \<^theory>;
val _ = declaration_refuse "definition name collision" (fn () =>
  OpenTheory_Article.replay true (Named_Target.theory_init collision_theory)
    (declaration_article "new_definition"));
val _ = declaration_refuse "unmapped constant" (fn () =>
  OpenTheory_Article.read \<^context> (declaration_article "locale_definition"));
\<close>

opentheory_article "new_definition.art"

lemma new_identity_usable:
  "ot_def_353a46726573682f383a6964656e74697479 (x::bool) = x"
  using ot_import_1 by metis

ML \<open>
val repeated = OpenTheory_Article.read \<^context> (declaration_article "new_definition");
val _ = declaration_assert (length repeated = 2 andalso
  null (Thm.hyps_of (hd repeated))) "new definition mapping did not survive publication";
\<close>

opentheory_article "new_specification.art"

lemma simultaneous_definitions_usable:
  "ot_def_353a46726573682f343a74727565 = True"
  "ot_def_353a46726573682f353a66616c7365 = False"
  by (simp_all add: ot_def_353a46726573682f343a74727565_def
    ot_def_353a46726573682f353a66616c7365_def)

ML \<open>
val _ = declaration_assert (Thm.prop_of @{thm ot_import_3} aconv
  @{prop "(ot_def_353a46726573682f343a74727565 = True) =
    (ot_def_353a46726573682f353a66616c7365 = False)"})
  "simultaneous definition theorem differs";
val _ = List.app (fn th => declaration_assert
  (null (Thm.hyps_of th) andalso null (Thm_Deps.all_oracles [th])) "global definition has assumptions")
  @{thms ot_import_1 ot_import_2 ot_import_3};
val _ = OpenTheory_Article.check_theory \<^theory>;
\<close>

context source_model
begin

ML \<open>
val _ = declaration_refuse "published hypotheses mismatch" (fn () =>
  OpenTheory_Article.read \<^context> (declaration_article "locale_erased_hypothesis"));
val _ = declaration_refuse "parameter type instance mismatch" (fn () =>
  OpenTheory_Article.read \<^context> (declaration_article "locale_wrong_instance"));
val _ = declaration_refuse "missing checked article evidence" (fn () =>
  OpenTheory_Article.read \<^context> (File.read
    (Resources.master_directory \<^theory> + Path.explode "refuse/forged_axiom.art")));
val open_results = OpenTheory_Article.read \<^context> (declaration_article "locale_open");
val _ = declaration_assert (length open_results = 1 andalso
  Thm.prop_of (hd open_results) aconv \<^prop>\<open>p\<close> andalso
  member (op aconv) (Thm.hyps_of (hd open_results)) \<^prop>\<open>p\<close>)
  "explicit article hypothesis lost";
val _ = declaration_refuse "local evidence has external hypotheses" (fn () =>
  OpenTheory_Article.add_local_fact (Thm.assume (Thm.cterm_of \<^context> \<^prop>\<open>False\<close>)) \<^context>);
\<close>

opentheory_article "locale_definition.art"

lemma locale_result_usable: ot_def_353a46726573682f343a636f7079
  by (fact ot_import_6)

lemma locale_definition_exact: "ot_def_353a46726573682f343a636f7079 = p"
  by (fact ot_import_5)

end

ML \<open>
val exported = @{thm source_model.ot_import_6};
val _ = declaration_assert (not (Thm.no_prems exported)) "locale assumption escaped globally";
val _ = declaration_assert (null (Thm.hyps_of exported) andalso
  null (Thm_Deps.all_oracles [exported])) "locale export is not a closed conditional theorem";
val _ = declaration_refuse "unmapped constant" (fn () =>
  OpenTheory_Article.read \<^context> (declaration_article "locale_open"));
val _ = OpenTheory_Article.check_theory \<^theory>;
\<close>

interpretation concrete: source_model True by unfold_locales simp
lemma interpreted_result: "source_model.ot_def_353a46726573682f343a636f7079 True"
  by (fact concrete.locale_result_usable)

context polymorphic_model
begin
ML \<open>
val _ = declaration_refuse "changed fixed parameter" (fn () =>
  OpenTheory_Article.read \<^context> (declaration_article "locale_changed_parameter"));
\<close>
end

ML \<open>
val _ = File.write (Path.explode "$ISABELLE_BRIDGE_HOME/build/import/declarations.json")
  ("{\"passed\":true,\"new_definitions\":4,\"checked_exports\":6,\"refusals\":" ^
    string_of_int (!declaration_refusals) ^ "}\n");
\<close>

end
