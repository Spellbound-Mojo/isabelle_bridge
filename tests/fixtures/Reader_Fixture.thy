theory Reader_Fixture
  imports Main
begin

class bridge_pointed =
  fixes bridge_point :: 'a

class bridge_refined = bridge_pointed

instantiation bool :: bridge_pointed
begin
definition bridge_point_bool :: bool where "bridge_point_bool = True"
instance ..
end

typedef bridge_singleton = "{True}" by auto

definition marker :: bool where "marker = True"
lemma marker_true: marker by (simp add: marker_def)
lemma sorted_refl: "(x :: 'a::bridge_pointed) = x" by rule

end
