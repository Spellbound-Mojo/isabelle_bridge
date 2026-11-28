theory Phantom_Typedef
  imports Main
begin

typedef ('a::finite, 'b, 'c::finite) bridge_phantom = "UNIV :: 'b set"
  by simp

lemma bridge_phantom_roundtrip:
  "Abs_bridge_phantom (Rep_bridge_phantom x) = x"
  by (rule Rep_bridge_phantom_inverse)

end
