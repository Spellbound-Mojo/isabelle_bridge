theory Extra_Axiom_Fixture
  imports Definition_Fixture
begin

axiomatization surprise :: bool where surprise_axiom: surprise
lemma apparently_safe: "True" by rule

end
