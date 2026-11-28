theory Sorted_Typedef
  imports Main
begin

typedef 'a bridge_sorted = "UNIV :: 'a::finite set"
  by simp

lemma bridge_sorted_roundtrip:
  "Abs_bridge_sorted (Rep_bridge_sorted x) = x"
  by (rule Rep_bridge_sorted_inverse)

end
