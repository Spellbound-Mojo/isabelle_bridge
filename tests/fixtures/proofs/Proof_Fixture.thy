theory Proof_Fixture
  imports HOL.HOL
begin

lemma implication: "A \<Longrightarrow> A" by assumption
lemma quantified: "\<And>x::'a. x \<equiv> x" by (rule reflexive)
lemma application: "(\<And>x::'a. P x) \<Longrightarrow> P y" by assumption
lemma abstraction:
  assumes step: "\<And>x::'a. P x \<Longrightarrow> Q x" and all: "\<And>x. P x"
  shows "\<forall>x. Q x"
proof (rule allI)
  fix x
  show "Q x" by (rule step, rule all)
qed
lemma named_reference: "A \<Longrightarrow> A" by (rule implication)
lemma hol_reference: "True" by (rule TrueI)
lemma eta: "(\<lambda>x. f x) \<equiv> f" by (rule reflexive)

end
