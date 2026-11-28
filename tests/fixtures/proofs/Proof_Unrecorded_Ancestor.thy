theory Proof_Unrecorded_Ancestor
  imports Main
begin

(* This uses an anonymous class-relation proof from the ordinary HOL heap.
   Recording only this child cannot recover that body. The reader must refuse. *)
lemma sorted_reference: "(x::'a::linorder) \<le> x" by (rule order_refl)

end
