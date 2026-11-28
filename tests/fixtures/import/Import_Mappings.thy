theory Import_Mappings
  imports OpenTheory_Import.OpenTheory_Import
begin

lemma unit_abs_rep: "(\<lambda>a. Abs_unit (Rep_unit a)) = (\<lambda>a::unit. a)"
  by (simp add: fun_eq_iff Rep_unit_inverse)
lemma unit_rep_abs:
  "(\<lambda>r. Rep_unit (Abs_unit r) = r) = (\<lambda>r. (\<lambda>p::bool. p) r)"
  using type_definition_unit
  by (metis (full_types) mem_Collect_eq singleton_conv2 type_definition.Abs_inverse
      type_definition.Rep)
lemma unit_abs_rep_v5: "Abs_unit (Rep_unit a) = a"
  by (fact Rep_unit_inverse)
lemma unit_rep_abs_v5: "(\<lambda>p::bool. p) r = (Rep_unit (Abs_unit r) = r)"
  using unit_rep_abs by (metis)

setup \<open>
  OpenTheory_Article.map_const (["Mapped", "identity"], \<^const_name>\<open>id\<close>) #>
  OpenTheory_Article.map_const (["Mapped", "spec"], \<^const_name>\<open>id\<close>) #>
  OpenTheory_Article.map_type (["Mapped", "unit"], \<^type_name>\<open>unit\<close>) #>
  OpenTheory_Article.map_const (["Mapped", "abs"], \<^const_name>\<open>Abs_unit\<close>) #>
  OpenTheory_Article.map_const (["Mapped", "rep"], \<^const_name>\<open>Rep_unit\<close>) #>
  OpenTheory_Article.map_type (["External", "d95fdca9a54835ee5082c33aa2cba0bbfa258e69bc27958686dc5af62da62b80e_0"], \<^type_name>\<open>bool\<close>) #>
  OpenTheory_Article.map_const (["External", "de1675e645592fd531f31d301c158666de4ad2da34e9462eb6ba85f7d29eee8a6_0"], \<^const_name>\<open>HOL.conj\<close>) #>
  OpenTheory_Article.map_const (["External", "dc3e7dcc0531e98a1a920e928efd96493464dce8a9e785a1ad44064c1cbb70a6b_0"], \<^const_name>\<open>False\<close>) #>
  fold OpenTheory_Article.add_fact @{thms id_def unit_abs_rep unit_rep_abs unit_abs_rep_v5 unit_rep_abs_v5}
\<close>

ML \<open>
val applied = Thm.cterm_of \<^context> (Abs ("p", HOLogic.boolT, Bound 0) $ \<^term>\<open>True\<close>);
val witness = Thm.equal_elim
  (Thm.symmetric (Conv.arg_conv (Thm.beta_conversion false) (HOLogic.mk_judgment applied))) @{thm TrueI};
\<close>
setup \<open>OpenTheory_Article.add_fact witness\<close>

end
