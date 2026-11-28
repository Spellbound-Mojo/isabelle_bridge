theory Import_Hostile
  imports OpenTheory_Import.OpenTheory_Import
begin

text \<open>An intentional negative fixture: even a true conclusion must not
make an unsupported axiom in the selected mapping theory acceptable.\<close>
axiomatization hostile :: bool where hostile_axiom: hostile

ML \<open>
val _ = case Exn.capture (OpenTheory_Article.read \<^context>) "" of
  Exn.Exn (ERROR message) =>
    if String.isSubstring "unsupported axioms" message then () else error message
  | _ => error "accepted a mapping theory with an extra axiom";
\<close>

end
