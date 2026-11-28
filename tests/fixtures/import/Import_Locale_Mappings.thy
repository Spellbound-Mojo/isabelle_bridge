theory Import_Locale_Mappings
  imports OpenTheory_Import.OpenTheory_Import
begin

locale source_model =
  fixes p :: bool
  assumes source_axiom: p
begin

local_setup \<open>OpenTheory_Article.map_parameter (["Source", "p"], \<^term>\<open>p\<close>)\<close>
local_setup \<open>OpenTheory_Article.add_local_fact @{thm source_axiom}\<close>

end

locale polymorphic_model = fixes x :: 'ot_41
begin
local_setup \<open>OpenTheory_Article.map_parameter (["Source", "x"], \<^term>\<open>x\<close>)\<close>
end

end
