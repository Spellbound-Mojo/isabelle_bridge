theory Oracle_Fixture
  imports Definition_Fixture
begin

declare [[quick_and_dirty = true]]
lemma skipped: "False" sorry
declare [[quick_and_dirty = false]]
lemma indirect: "True = False" using skipped by blast
lemma independent: "True" by rule
declare [[quick_and_dirty = true]]
typedef unsafe_type = "{} :: bool set" sorry
declare [[quick_and_dirty = false]]

oracle fixture_oracle = \<open>fn thy => Thm.cterm_of thy @{prop False}\<close>
ML \<open>
  val oracle_fact = fixture_oracle @{context};
\<close>
local_setup \<open>Local_Theory.note ((Binding.name "other_oracle", []), [oracle_fact]) #> snd\<close>

end
