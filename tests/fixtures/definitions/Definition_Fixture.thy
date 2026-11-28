theory Definition_Fixture
  imports Main
begin

definition first_marker :: bool where "first_marker = True"
definition second_marker :: bool where "second_marker = first_marker"
lemma marker_holds: second_marker by (simp add: first_marker_def second_marker_def)

class fixture_pointed =
  fixes fixture_point :: 'a

instantiation nat :: fixture_pointed
begin
definition fixture_point_nat :: nat where "fixture_point_nat = 0"
instance ..
end

typedef fixture_singleton = "{True}" by auto

end
