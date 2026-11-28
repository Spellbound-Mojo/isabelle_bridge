theory OpenTheory_Import
  imports Main
  keywords "opentheory_article" :: thy_load
begin

text \<open>Checked equations for the fixed OpenTheory bool interpretation.
These are proofs in HOL, not axioms supplied by an article.\<close>

lemma ot_true: "True = ((\<lambda>p::bool. p) = (\<lambda>p. p))"
  by simp
lemma ot_and:
  "(\<and>) = (\<lambda>p q. (\<lambda>f. f p q :: bool) = (\<lambda>f. f True True))"
  by (metis (full_types))
lemma ot_imp: "(\<longrightarrow>) = (\<lambda>p q. (p \<and> q) = p)"
  by auto
lemma ot_all: "All = (\<lambda>P::'a \<Rightarrow> bool. P = (\<lambda>x. True))"
  by auto
lemma ot_false: "False = (\<forall>p. p)"
  by auto
lemma ot_or:
  "(\<or>) = (\<lambda>p q. \<forall>r. (p \<longrightarrow> r) \<longrightarrow> (q \<longrightarrow> r) \<longrightarrow> r)"
  by auto
lemma ot_exists:
  "Ex = (\<lambda>P::'a \<Rightarrow> bool. \<forall>q. (\<forall>x. P x \<longrightarrow> q) \<longrightarrow> q)"
  by auto
lemma ot_not: "Not = (\<lambda>p. p \<longrightarrow> False)"
  by simp
lemma ot_unique:
  "Ex1 = (\<lambda>P::'a \<Rightarrow> bool. Ex P \<and> (\<forall>x y. P x \<and> P y \<longrightarrow> x = y))"
  by auto
lemma ot_cond:
  "If = (\<lambda>t (t1::'a) t2. SOME x. (t = True \<longrightarrow> x = t1) \<and> (t = False \<longrightarrow> x = t2))"
  unfolding fun_eq_iff by auto
lemma ot_choice: "\<forall>P x::'a. P x \<longrightarrow> P (Eps P)"
  by (auto intro: someI)

ML_file \<open>opentheory_article.ML\<close>

end
