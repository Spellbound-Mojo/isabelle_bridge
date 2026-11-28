theory Import_Custom
  imports OpenTheory_Import.OpenTheory_Import
begin

definition bridge_id :: "'a \<Rightarrow> 'a" where "bridge_id = (\<lambda>x. x)"
typedef bridge_type = "{True}" by auto
type_synonym bridge_list = "bool list"
type_synonym 'a bridge_double = "'a * 'a"

setup \<open>
  OpenTheory_Article.map_const (["Mapped", "identity"], \<^const_name>\<open>bridge_id\<close>) #>
  OpenTheory_Article.add_fact @{thm bridge_id_def}
\<close>

setup \<open>fn thy => OpenTheory_Article.map_type
  (["Mapped", "existing_type"], Sign.intern_type thy "bridge_list") thy |>
  OpenTheory_Article.map_type (["Mapped", "double"], Sign.intern_type thy "bridge_double")\<close>

ML \<open>
val results = OpenTheory_Article.read \<^context> (File.read
  (Resources.master_directory \<^theory> + Path.basic "type_synonym.art"));
val _ = if length results = 1 andalso Thm.prop_of (hd results) aconv
  @{prop "(ot_78::bool list) = ot_78"} then () else error "specialized type mapping mismatch";
\<close>

ML \<open>
val text = File.read (Resources.master_directory \<^theory> + Path.basic "type_expansion_limit.art");
val _ = case Exn.capture (OpenTheory_Article.read \<^context>) text of
  Exn.Exn (ERROR message) => if String.isSubstring "type size limit" message then () else error message
  | _ => error "accepted an oversized expanded type synonym";
\<close>

opentheory_article "definition.art"
lemma checked_custom: "bridge_id = (\<lambda>x::bool. x)"
  by (fact ot_import_1)

end
