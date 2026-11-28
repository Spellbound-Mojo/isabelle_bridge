theory Proof_Constructors
  imports HOL.Typedef
begin

definition bridge_id :: "'a \<Rightarrow> 'a" where "bridge_id x = x"

class bridge_marker =
  fixes bridge_point :: 'a
  assumes bridge_point_refl: "bridge_point = bridge_point"

class bridge_child = bridge_marker +
  assumes bridge_child_refl: "(bridge_point::'a) = bridge_point"

instantiation bool :: bridge_marker
begin
definition bridge_point_bool :: bool where "bridge_point_bool = True"
instance by standard (rule refl)
end

lemma concrete_class: "(bridge_point::bool) = bridge_point"
  by (rule bridge_point_refl)

typedef bridge_unit = "{True}"
  by (rule exI[of _ True], rule singletonI)

end
