theory Import_Open
  imports OpenTheory_Import.OpenTheory_Import
begin

opentheory_article "reused_open.art"
lemma open_export_usable: "p \<Longrightarrow> p" by (fact ot_import_1)

ML \<open>
val th = @{thm ot_import_1};
val _ = if Thm.nprems_of th = 1 andalso null (Thm.hyps_of th) andalso
  Logic.strip_imp_concl (Thm.prop_of th) aconv hd (Thm.prems_of th)
  then () else error "open article export lost its premise";
\<close>

end
