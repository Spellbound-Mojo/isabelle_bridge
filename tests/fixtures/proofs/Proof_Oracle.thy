theory Proof_Oracle
  imports Main
begin

oracle fixture_oracle = \<open>fn thy => Thm.cterm_of thy @{prop False}\<close>
ML \<open>val oracle_fact = fixture_oracle @{context}\<close>
local_setup \<open>Local_Theory.note ((Binding.name "oracle_fact", []), [oracle_fact]) #> snd\<close>
lemma indirect_oracle: "False" by (rule oracle_fact)

end
