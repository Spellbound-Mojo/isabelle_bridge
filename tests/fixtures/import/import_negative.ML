(* Failure must be reported and leave the caller's immutable theory intact. *)
val refusal_dir = directory + Path.basic "refuse";
val refusal_files = File.read_dir refusal_dir |> filter (String.isSuffix ".art") |> sort_strings;
fun refused text expected =
  (case Exn.capture (OpenTheory_Article.read ctxt) text of
    Exn.Exn (ERROR message) => assert (String.isSubstring expected message)
      ("wrong refusal, expected " ^ quote expected ^ ": " ^ message)
  | Exn.Exn exn => Exn.reraise exn
  | Exn.Res _ => error ("accepted invalid article: " ^ expected));
val _ = List.app (fn file =>
  refused (File.read (refusal_dir + Path.basic file))
    (trim_line (File.read (refusal_dir + Path.basic (unsuffix ".art" file ^ ".expect"))))) refusal_files;
val _ = refused (String.implode [#"\192", #"\128"]) "invalid UTF-8";
val _ = refused (String.implode (replicate (16 * 1024 * 1024 + 1) #" ")) "article byte limit";
val _ = (case Exn.capture (OpenTheory_Article.map_const (["Data", "Bool", "T"], @{const_name False}))
    @{theory} of
  Exn.Exn (ERROR _) => () | _ => error "reserved mapping was overwritten");
val _ = (case Exn.capture (OpenTheory_Article.add_fact (Thm.assume @{cprop True})) @{theory} of
  Exn.Exn (ERROR _) => () | _ => error "open evidence was registered");
val oracle = Skip_Proof.make_thm @{theory} @{prop False};
val _ = (case Exn.capture (OpenTheory_Article.add_fact oracle) @{theory} of
  Exn.Exn (ERROR message) => assert (String.isSubstring "oracle" message) message
  | _ => error "oracle evidence was registered");
val _ = check "evidence" [(@{prop True}, [])];
val _ = writeln (string_of_int (length refusal_files + 4) ^ " explicit refusals: passed");

(* An independent finite HOL model checks every surviving mutation. *)
datatype value = B of bool | F of (value -> value);
fun equal (Type ("HOL.bool", [])) (B x) (B y) = x = y
  | equal (Type ("fun", [a, b])) (F f) (F g) = forall (fn x => equal b (f x) (g x)) (domain a)
  | equal _ _ _ = error "model type mismatch"
and domain (Type ("HOL.bool", [])) = [B false, B true]
  | domain (Type ("fun", [a, b])) =
      let
        val inputs = domain a
        fun tables 0 = [[]]
          | tables n = maps (fn x => map (cons x) (tables (n - 1))) (domain b)
      in map (fn outputs => F (fn x =>
        nth outputs (find_index (fn y => equal a x y) inputs))) (tables (length inputs)) end
  | domain _ = error "unsupported model type";
fun apply (F f) x = f x | apply _ _ = error "model application";
fun truth (B b) = b | truth _ = error "model proposition";
fun eval frees bounds (Free v) = the (AList.lookup (op =) frees v)
  | eval _ bounds (Bound i) = nth bounds i
  | eval frees bounds (f $ x) = apply (eval frees bounds f) (eval frees bounds x)
  | eval frees bounds (Abs (_, _, b)) = F (fn x => eval frees (x :: bounds) b)
  | eval _ _ (Const ("HOL.eq", Type ("fun", [a, _]))) = F (fn x => F (fn y => B (equal a x y)))
  | eval _ _ (Const ("HOL.True", _)) = B true
  | eval _ _ (Const ("HOL.False", _)) = B false
  | eval _ _ t = error ("unsupported model term: " ^ ML_Syntax.print_term t);
fun model th =
  let
    val conclusion = HOLogic.dest_Trueprop (Thm.prop_of th)
    val hyps = map HOLogic.dest_Trueprop (Thm.hyps_of th)
    val vars = fold Term.add_frees (conclusion :: hyps) []
    fun valuations [] = [[]]
      | valuations (v :: vs) = maps (fn x => map (cons (v, x)) (valuations vs)) (domain (#2 v))
    val _ = assert (length vars <= 8) "mutation has too many model variables"
  in assert (forall (fn env => not (forall (truth o eval env []) hyps) orelse
       truth (eval env [] conclusion)) (valuations vars)) "accepted mutation is false in the finite model" end;
val seed = Unsynchronized.ref 1701;
fun random n = (seed := (!seed * 48271) mod 2147483647; !seed mod n);
val sample = article "rules_v6";
val alphabet = "0123456789\n\"# abcdefghijklmnopqrstuvwxyz";
val accepted = Unsynchronized.ref 0;
val rejected = Unsynchronized.ref 0;
val _ = List.app (fn _ =>
  let
    val at = random (size sample)
    val mutated = String.substring (sample, 0, at) ^ String.str (String.sub (alphabet, random (size alphabet))) ^
      String.extract (sample, at + 1, NONE)
  in case Exn.capture (OpenTheory_Article.read ctxt) mutated of
    Exn.Exn (ERROR _) => rejected := !rejected + 1
  | Exn.Exn exn => Exn.reraise exn
  | Exn.Res thms => (List.app model thms; accepted := !accepted + 1)
  end) (1 upto 400);
val _ = assert (!accepted > 0 andalso !rejected > 0) "mutation coverage is empty";
val _ = writeln ("mutations: " ^ string_of_int (!accepted) ^ " accepted and model checked, " ^
  string_of_int (!rejected) ^ " refused");
