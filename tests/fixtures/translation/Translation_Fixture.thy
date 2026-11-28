theory Translation_Fixture
  imports Complex_Main
begin

text \<open>The definite-description interpretation satisfies HOL's singleton
  axiom using choice alone. Non-unique predicates remain unspecified.\<close>

lemma description_singleton:
  "(SOME x. \<forall>y. (y = a) = (y = x)) = (a :: 'a)"
  by (rule some_equality) auto

text \<open>Generate 200 actual theorems with Isabelle's kernel. Nine families
  use HOL reflexivity; one uses Pure reflexivity. Depth, type structure, and
  numerals vary within each family. There is no oracle or admitted statement.\<close>

ML \<open>
local
  fun nest 0 f x = x
    | nest n f x = nest (n - 1) f (f x);
  fun list_type n = nest n (fn s => "(" ^ s ^ " list)") "'a";
  fun expression family n =
    (case family of
      0 => nest (n + 1) (fn s => "(if p then (~ " ^ s ^ ") else q)") "r"
    | 1 => "(%x::'a. " ^ nest (n + 1) (fn s => "(f " ^ s ^ ")") "x" ^ ")"
    | 2 => nest (n + 1) (fn s => "(ALL x::'a. P x --> " ^ s ^ ")") "q"
    | 3 => nest (n + 1) (fn s => "(inverse (" ^ s ^ ") + (0::'a::field))") "x"
    | 4 => nest (n + 1)
        (fn s => "(" ^ (if n mod 2 = 0 then "THE" else "SOME") ^
          " x::'a. x = (" ^ s ^ "))") "z"
    | 5 => "TYPE(" ^ nest n (fn s => "(" ^ s ^ " list)") "('a::field)" ^ ")"
    | 6 => nest (n + 1) (fn s => "((p::bool) = " ^ s ^ ")") "q"
    | 7 => "map (%x::nat. x + " ^ string_of_int n ^ ") (replicate " ^
        string_of_int (n + 1) ^ " 0)"
    | 8 => "(HOL.All :: (" ^ list_type n ^ " => bool) => bool)"
    | _ => "(%x::'a. %y::'b. (x, " ^
        nest (n + 1) (fn s => "(f " ^ s ^ ")") "y" ^ "))");

  fun add i thy =
    let
      val ctxt = Proof_Context.init_global thy;
      val family = i mod 10;
      val t = Syntax.read_term ctxt (expression family (i div 10));
      val thm =
        if family = 6 then Thm.reflexive (Thm.cterm_of ctxt t)
        else Goal.prove ctxt [] [] (HOLogic.mk_Trueprop (HOLogic.mk_eq (t, t)))
          (fn {context, ...} => resolve_tac context [@{thm refl}] 1);
      val name = "generated_" ^ StringCvt.padLeft #"0" 3 (string_of_int i);
    in snd (Global_Theory.add_thms
      [((Binding.name name, Drule.export_without_context thm), [])] thy) end;
in
  val _ = Theory.setup (fold add (0 upto 199));
end
\<close>

end
