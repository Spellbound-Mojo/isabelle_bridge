(* Standard OpenTheory replay. Every theorem is constructed by Isabelle rules.
   The equality-rule adaptations follow HOL/Import/import_rule.ML
   (Kaliszyk, Krauss and the Isabelle contributors); no oracle entry point
   from that importer is used. *)
structure OpenTheory_Article =
struct

val max_bytes = 16 * 1024 * 1024
val max_commands = 2000000
val max_objects = 200000
val max_nodes = 100000
val max_depth = 1024

fun require b msg = if b then () else error msg
fun same (x, y) = Thm.term_of x aconv Thm.term_of y
fun mk_trueprop t = HOLogic.mk_judgment t
fun conclusion th = HOLogic.dest_judgment (Thm.cprop_of th)

fun to_obj th =
  let
    val (t, u) = Thm.dest_equals (Thm.cprop_of th)
    val A = Thm.ctyp_of_cterm t
    val rule = \<^instantiate>\<open>(no_beta) 'a = A and t and u
      in lemma \<open>t \<equiv> u \<Longrightarrow> t = u\<close> by simp\<close>
  in Thm.implies_elim rule th end

fun to_meta th =
  let
    val (t, u) = Thm.dest_binop (conclusion th)
    val A = Thm.ctyp_of_cterm t
    val rule = \<^instantiate>\<open>(no_beta) 'a = A and t and u
      in lemma \<open>t = u \<Longrightarrow> t \<equiv> u\<close> by simp\<close>
  in Thm.implies_elim rule th end

fun eq_mp eq th =
  let
    val (P, Q) = Thm.dest_binop (conclusion eq)
    val rule = \<^instantiate>\<open>(no_beta) P and Q
      in lemma \<open>P = Q \<Longrightarrow> P \<Longrightarrow> Q\<close> by (fact iffD1)\<close>
  in Thm.implies_elim (Thm.implies_elim rule eq) th end

fun antisym a b =
  let
    val P = conclusion a
    val Q = conclusion b
    val rule = \<^instantiate>\<open>(no_beta) P and Q
      in lemma \<open>(Q \<Longrightarrow> P) \<Longrightarrow> (P \<Longrightarrow> Q) \<Longrightarrow> P = Q\<close>
        by (rule iffI)\<close>
  in Thm.implies_elim (Thm.implies_elim rule (Thm.implies_intr (mk_trueprop Q) a))
       (Thm.implies_intr (mk_trueprop P) b) end

(* Bound expanded syntax as well as the input graph: dictionary sharing must
   not hide an exponentially large term from later matching or substitution. *)
fun check_type T =
  let
    fun walk [] _ = ()
      | walk ((t, d) :: rest) n =
          (require (n < max_nodes andalso d < max_depth) "type size limit";
           walk (case t of Type (_, ts) => map (fn u => (u, d + 1)) ts @ rest
             | _ => rest) (n + 1))
  in walk [(T, 0)] 0 end

fun check_term t =
  let
    fun walk [] _ = ()
      | walk ((u, d) :: rest) n =
          (require (n < max_nodes andalso d < max_depth) "term size limit";
           walk (case u of
               f $ x => (f, d + 1) :: (x, d + 1) :: rest
             | Abs (_, T, b) => (check_type T; (b, d + 1) :: rest)
             | Const (_, T) => (check_type T; rest)
             | Free (_, T) => (check_type T; rest)
             | Var _ => error "schematic variable in article syntax"
             | Bound _ => rest) (n + 1))
  in walk [(t, 0)] 0 end

fun clean raw =
  let val th = Thm.strip_shyps raw
  in (require (null (Thm.tpairs_of th)) "unresolved theorem constraints";
   require (null (Thm_Deps.all_oracles [th])) "oracle-dependent evidence";
   require (null (Thm.extra_shyps th)) "unresolved theorem sort hypotheses"; th) end

fun checked th =
  (require (Thm.no_prems th) "undischarged meta premise";
   check_term (Thm.prop_of th);
   require (length (Thm.hyps_of th) <= max_nodes) "hypothesis limit";
   List.app check_term (Thm.hyps_of th); th)

fun name_key parts = space_implode "/" (map (fn s => string_of_int (size s) ^ ":" ^ s) parts)
fun global [name] = name
  | global _ = error "variable name must be global"
fun encode s = String.translate (fn c =>
  let val i = Char.ord c val digits = "0123456789abcdef"
  in String.implode [String.sub (digits, i div 16), String.sub (digits, i mod 16)] end) s
fun tname s = "'ot_" ^ encode s
fun vname s = "ot_" ^ encode s

val builtin_types = [("bool", \<^type_name>\<open>bool\<close>), ("->", \<^type_name>\<open>fun\<close>)]
val builtin_consts =
  [("=", \<^const_name>\<open>HOL.eq\<close>), ("select", \<^const_name>\<open>Eps\<close>),
   ("Data.Bool.T", \<^const_name>\<open>True\<close>), ("Data.Bool.F", \<^const_name>\<open>False\<close>),
   ("Data.Bool./\\", \<^const_name>\<open>HOL.conj\<close>), ("Data.Bool.\\/", \<^const_name>\<open>HOL.disj\<close>),
   ("Data.Bool.==>", \<^const_name>\<open>HOL.implies\<close>), ("Data.Bool.!", \<^const_name>\<open>All\<close>),
   ("Data.Bool.?", \<^const_name>\<open>Ex\<close>), ("Data.Bool.~", \<^const_name>\<open>Not\<close>),
   ("Data.Bool.?!", \<^const_name>\<open>Ex1\<close>), ("Data.Bool.cond", \<^const_name>\<open>If\<close>)]
val builtin_facts = @{thms ot_true ot_and ot_imp
  ot_all ot_false ot_or ot_exists ot_not
  ot_unique ot_cond ot_choice TrueI}

(* Mappings are caller-selected interpretations, not decoded identities. *)
structure Mappings = Theory_Data
(
  type T = string Symtab.table * string Symtab.table * thm list
  val empty = (Symtab.empty, Symtab.empty, [])
  fun merge ((a, b, p), (c, d, q)) =
    (Symtab.merge (op =) (a, c), Symtab.merge (op =) (b, d), Thm.merge_thms (p, q))
)

fun map_type (article, native) thy =
  ((case Type.the_decl (Sign.tsig_of thy) (native, Position.none) of
      Type.Nonterminal => error "mapping target is not a logical type" | _ => ());
   require (not (exists (fn (n, _) => Long_Name.explode n = article) builtin_types)) "reserved bool type mapping";
   Mappings.map (fn (ts, cs, fs) => (Symtab.update_new (name_key article, native) ts, cs, fs)) thy)

fun map_const (article, native) thy =
  (ignore (Sign.the_const_type thy native);
   require (not (exists (fn (n, _) => Long_Name.explode n = article) builtin_consts)) "reserved bool constant mapping";
   Mappings.map (fn (ts, cs, fs) => (ts, Symtab.update_new (name_key article, native) cs, fs)) thy)

fun add_fact raw thy =
  let
    val th = Thm.transfer thy raw |> clean
    val _ = require (null (Thm.hyps_of th)) "mapped evidence has hypotheses"
    val proof = if can Logic.dest_equals (Thm.prop_of th) then to_obj th else th
  in Mappings.map (fn (ts, cs, fs) => (ts, cs, Thm.add_thm proof fs)) thy end

(* Local registrations are transported with the locale, never installed as
   global axioms. Definitions use the same data for their checked equations. *)
structure Scoped = Generic_Data
(
  type T = term Symtab.table * term Symtab.table * thm list
  val empty = (Symtab.empty, Symtab.empty, [])
  fun merge ((p, d, f), (q, e, g)) =
    (Symtab.merge (op aconv) (p, q), Symtab.merge (op aconv) (d, e), Thm.merge_thms (f, g))
)

fun scoped ctxt = Scoped.get (Context.Proof ctxt)
fun ambient ctxt = map Thm.term_of (Assumption.all_assms_of ctxt)
fun subset xs ys = forall (fn x => member (op aconv) ys x) xs
fun local_evidence ctxt raw =
  let
    val th = Thm.transfer' ctxt raw |> clean
    val _ = require (subset (Thm.hyps_of th) (ambient ctxt)) "local evidence has external hypotheses"
  in if can Logic.dest_equals (Thm.prop_of th) then to_obj th else th end

fun register_scoped f = Local_Theory.declaration
  {syntax = false, pervasive = false, pos = Position.none} f

fun add_local_fact raw ctxt =
  let val th = local_evidence ctxt raw
  in register_scoped (fn phi => Scoped.map (fn (p, d, fs) =>
    (p, d, Thm.add_thm (Morphism.thm phi th) fs))) ctxt end

fun map_parameter (article, value) ctxt =
  let
    val (name, _) = dest_Free value handle TERM _ => error "parameter must be a fixed free variable"
    val _ = require (Variable.is_fixed ctxt name) "parameter must be fixed in the context"
    val _ = ignore (Thm.cterm_of ctxt value)
    val key = name_key article
    val (_, cs, _) = Mappings.get (Proof_Context.theory_of ctxt)
    val (ps, ds, _) = scoped ctxt
    val _ = require (not (exists (fn (n, _) => Long_Name.explode n = article) builtin_consts))
      "reserved bool constant mapping"
    val _ = require (not (Symtab.defined cs key orelse Symtab.defined ps key orelse Symtab.defined ds key))
      "duplicate parameter mapping"
  in register_scoped (fn phi => Scoped.map (fn (p, d, fs) =>
    (Symtab.update_new (key, Morphism.term phi value) p, d, fs))) ctxt end

(* The selected theory may add conservative definitions, never raw axioms.
   The pinned Main theory is the fixed HOL foundation. *)
fun check_theory thy =
  let
    val base = Symtab.make (Theory.all_axioms_of \<^theory>\<open>Main\<close>)
    val definitions = map #2 (Defs.dest_constdefs [] (Theory.defs_of thy))
    val typedefs = maps (fn n => map (#axiom_name o #1) (Typedef.get_info_global thy n))
      (Sign.logical_types thy)
    val permitted = Symtab.make_set (definitions @ typedefs)
    fun universal p =
      (case try Logic.dest_implies p of SOME (a, b) => universal a andalso universal b
      | NONE => (case try Logic.dest_of_class p of SOME (_, c) => c = "HOL.type" | NONE => false))
    fun universal_arity prop = universal prop andalso
      (case try Logic.dest_of_class (Logic.strip_imp_concl prop) of
        SOME (Type (name, args), "HOL.type") =>
          exists (fn (c, domain) => c = "HOL.type" andalso length domain = length args)
            (Symtab.lookup_list (Sorts.arities_of (Sign.classes_of thy)) name)
      | _ => false)
    fun allowed (name, prop) =
      (case Symtab.lookup base name of SOME p => p aconv prop
      | NONE => Symtab.defined permitted name orelse universal_arity prop)
    val unknown = filter_out allowed (Theory.all_axioms_of thy)
  in require (null unknown) ("mapping theory has unsupported axioms: " ^ commas (map #1 unknown)) end

fun valid_utf8 text =
  let
    val n = size text
    fun byte i = Char.ord (String.sub (text, i))
    fun continuation i = i < n andalso byte i >= 128 andalso byte i < 192
    fun loop i = if i = n then () else
      let
        val b = byte i
        val width = if b < 128 then 1 else if b >= 194 andalso b <= 223 then 2
          else if b >= 224 andalso b <= 239 then 3
          else if b >= 240 andalso b <= 244 then 4 else 0
        val _ = require (width > 0 andalso i + width <= n andalso
          forall continuation ((i + 1) upto (i + width - 1))) "invalid UTF-8"
        val _ = if width < 3 then () else
          require ((b <> 224 orelse byte (i + 1) >= 160) andalso
            (b <> 237 orelse byte (i + 1) < 160) andalso
            (b <> 240 orelse byte (i + 1) >= 144) andalso
            (b <> 244 orelse byte (i + 1) < 144)) "invalid UTF-8"
      in loop (i + width) end
  in loop 0 end

(* Name component boundaries remain significant, including escaped dots. *)
datatype token = Number of int | Name of string list | Command of string
fun token text start =
  let
    val n = size text
    fun at i = String.sub (text, i)
    fun space c = c = #" " orelse c = #"\t" orelse c = #"\n" orelse c = #"\r"
    fun skip i = if i = n then i
      else if space (at i) then skip (i + 1)
      else if at i = #"#" then comment (i + 1) else i
    and comment i = if i = n orelse at i = #"\n" then skip i else comment (i + 1)
    val first = skip start
    fun quoted i chars parts =
      (require (i < n andalso i - first <= 65536) "unterminated or oversized name";
       case at i of
         #"\"" => (Name (rev (String.implode (rev chars) :: parts)), i + 1)
       | #"." => quoted (i + 1) [] (String.implode (rev chars) :: parts)
       | #"\\" =>
           (require (i + 1 < n) "unterminated name escape";
            require (member (op =) [#".", #"\\", #"\""] (at (i + 1))) "invalid name escape";
            quoted (i + 2) (at (i + 1) :: chars) parts)
       | c => (require (Char.ord c >= 32 andalso Char.ord c <> 127) "control byte in name";
           quoted (i + 1) (c :: chars) parts))
    fun end_word i = if i = n orelse space (at i) orelse at i = #"#" then i
      else (require (i - first < 65536) "oversized token"; end_word (i + 1))
    fun word () =
      let
        val stop = end_word first
        val s = String.substring (text, first, stop - first)
        val digits = if String.isPrefix "-" s then String.extract (s, 1, NONE) else s
        val numeric = size s > 0 andalso (Char.isDigit (at first) orelse at first = #"-")
      in
        if numeric then
          (require (size digits > 0 andalso List.all Char.isDigit (String.explode digits)) "invalid number";
           require (digits = "0" orelse not (String.isPrefix "0" digits)) "noncanonical number";
           require (s <> "-0") "noncanonical number";
           (Number (the (Int.fromString s) handle Option => error "number out of range"), stop))
        else (Command s, stop)
      end
  in if first = n then NONE else SOME (first,
    if at first = #"\"" then quoted (first + 1) [] [] else word ()) end

datatype constant = Native of string | Parameter of term | Defined of term
type sequent = {proof: thm, hypotheses: cterm list}
datatype object = N of int | Q of string list | L of int * object list |
  O of string | C of constant | Y of typ | V of cterm | T of cterm | H of sequent

fun replay declarations initial_ctxt text =
  let
    val _ = require (size text <= max_bytes) "article byte limit"
    val _ = valid_utf8 text
    val thy = Proof_Context.theory_of initial_ctxt
    val _ = check_theory thy
    val (type_maps, const_maps, mapped_facts) = Mappings.get thy
    val current = Unsynchronized.ref initial_ctxt
    fun ctxt () = !current
    fun current_theory () = Proof_Context.theory_of (ctxt ())
    fun fixed t = forall (fn (n, ty) =>
      Variable.is_fixed initial_ctxt n andalso
      Variable.default_type initial_ctxt n = SOME ty) (Term.add_frees t [])
    fun check_parameters t =
      List.app (fn (n, ty) => if Variable.is_fixed initial_ctxt n then
        require (Variable.default_type initial_ctxt n = SOME ty) "changed fixed parameter" else ())
        (Term.add_frees t [])
    val stack = Unsynchronized.ref ([]: object list)
    val stack_size = Unsynchronized.ref 0
    val dictionary = Unsynchronized.ref (Inttab.empty: object Inttab.table)
    val used_constants = Unsynchronized.ref Symtab.empty
    val used_types = Unsynchronized.ref Symtab.empty
    val results = Unsynchronized.ref ([]: sequent list)
    val version = Unsynchronized.ref 5
    val count = Unsynchronized.ref 0
    fun push x = (require (!stack_size < max_objects) "stack limit";
      stack := x :: !stack; stack_size := !stack_size + 1)
    fun pop () = (case !stack of [] => error "stack underflow"
      | x :: xs => (stack := xs; stack_size := !stack_size - 1; x))
    fun number () = case pop () of N x => x | _ => error "expected number"
    fun name () = case pop () of Q x => x | _ => error "expected name"
    fun list () = case pop () of L (_, xs) => xs | _ => error "expected list"
    fun typ () = case pop () of Y x => x | _ => error "expected type"
    fun term () = case pop () of T x => x | _ => error "expected term"
    fun variable () = case pop () of V x => x | _ => error "expected variable"
    fun theorem () = case pop () of H x => x | _ => error "expected theorem"
    fun cterm t =
      let
        val _ = check_term t
        val names = Term.add_free_names t []
        val serial = Unsynchronized.ref 0
        fun fresh () =
          let val n = "ot_bound_" ^ string_of_int (!serial)
            val _ = serial := !serial + 1
          in if member (op =) names n then fresh () else n end
        fun certify (f $ x) = Thm.apply (certify f) (certify x)
          | certify (Abs (n, ty, body)) =
              let val x = Thm.cterm_of (ctxt ()) (Free (fresh (), ty))
              in Thm.lambda_name (n, x) (certify (Term.subst_bound (Thm.term_of x, body))) end
          | certify atom = Thm.cterm_of (ctxt ()) atom
      in certify t end
    fun pterm t = (check_term (Thm.term_of t); check_parameters (Thm.term_of t); push (T t))
    fun verify ({proof, hypotheses}: sequent) =
      let
        val _ = checked proof
        val _ = require (length hypotheses <= max_nodes) "hypothesis limit"
        val _ = List.app (check_parameters o Thm.term_of) hypotheses
        val _ = List.app check_parameters (Thm.prop_of proof :: Thm.hyps_of proof)
        val _ = require (subset (Thm.hyps_of proof)
          (map (Thm.term_of o mk_trueprop) hypotheses @ ambient (ctxt ())))
          "proof has external hypotheses"
      in {proof = proof, hypotheses = distinct same hypotheses} end
    fun pthm hs th = push (H (verify {proof = th, hypotheses = hs}))
    fun lookup table maps parts kind =
      (case find_first (fn (n, _) => Long_Name.explode n = parts) table of
        SOME (_, native) => native
      | NONE => (case Symtab.lookup maps (name_key parts) of SOME native => native
          | NONE => error ("unmapped " ^ kind ^ " " ^ quote (space_implode "." parts))))
    fun find_constant n =
      let val (ps, ds, _) = scoped (ctxt ()) val key = name_key n
      in case Symtab.lookup ps key of SOME t => SOME (Parameter t) | NONE =>
        (case Symtab.lookup ds key of SOME t => SOME (Defined t) | NONE =>
          Option.map Native (try (fn () => lookup builtin_consts const_maps n "constant") ())) end
    fun constant n = case find_constant n of SOME c => c
      | NONE => error ("unmapped constant " ^ quote (space_implode "." n))
    fun instantiate_constant (Native c) ty = Const (c, ty)
      | instantiate_constant (Parameter t) ty =
          (require (fastype_of t = ty) "parameter type instance mismatch"; t)
      | instantiate_constant (Defined t) ty =
          let
            val index = Term.maxidx_of_term t + 1
            fun generalize (TFree (n, s)) = TVar ((n, index), s) | generalize u = u
            val scheme = Term.map_types (Term.map_atyps generalize) t
            val env = Sign.typ_match (current_theory ()) (fastype_of scheme, ty) Vartab.empty
            val result = Envir.subst_term_types env scheme
            val _ = require (fastype_of result = ty) "definition type instance mismatch"
          in check_parameters result; result end
    fun terms xs = map (fn T t => t | _ => error "expected term list") xs
    fun hyps () = terms (list ()) |> distinct same |> sort Thm.term_ord
    fun evidence hs goal =
      let
        val target = fold_rev (fn h => fn t => Logic.mk_implies (Thm.term_of (mk_trueprop h), t)) hs
          (Thm.term_of (mk_trueprop goal)) |> cterm
        fun match_evidence target raw =
          let
            val conversion = Thm.beta_conversion true target
            val normalized = Thm.rhs_of conversion
            val th = Conv.fconv_rule (Thm.beta_conversion true) raw
            val th' = Thm.instantiate (Thm.match (Thm.cprop_of th, normalized)) th
            val _ = require (Thm.prop_of th' aconv Thm.term_of normalized) "evidence statement mismatch"
          in Thm.equal_elim (Thm.symmetric conversion) th' end
        fun fit th =
          let
            val th' = match_evidence target th
            val _ = require (Thm.prop_of th' aconv Thm.term_of target) "evidence statement mismatch"
            val _ = require (subset (Thm.hyps_of th') (ambient (ctxt ()))) "evidence has external hypotheses"
          in fold (fn h => fn p => Thm.implies_elim p (Thm.assume (mk_trueprop h))) hs th' end
        val candidates = mapped_facts @ builtin_facts @ #3 (scoped (ctxt ())) @
          map (fn {proof, hypotheses} => fold_rev (Thm.implies_intr o mk_trueprop) hypotheses proof) (!results)
        val exact = get_first (try fit) candidates
      in case exact of SOME th => th | NONE =>
        if null hs then error "missing checked article evidence"
        else
          let
            fun closed th =
              let
                val th' = match_evidence (mk_trueprop goal) th
                val _ = require (subset (Thm.hyps_of th') (ambient (ctxt ())) andalso
                  Thm.prop_of th' aconv Thm.term_of (mk_trueprop goal)) "evidence statement mismatch"
              in fold (fn h => Thm.weaken (mk_trueprop h)) hs th' end
          in case get_first (try closed) candidates of SOME th => th
            | NONE => error "missing checked article evidence" end
      end
    fun binary rule =
      let val b = theorem () val a = theorem ()
      in pthm (#hypotheses a @ #hypotheses b) (rule (#proof a) (#proof b)) end
    fun remove_hyp p = filter_out (fn h => same (h, conclusion p))
    fun new_definition n body =
      let
        val _ = require (fixed (Thm.term_of body)) "definition has free term variables"
        val _ = require (forall (member (op =) (Term.add_tfreesT (Thm.typ_of_cterm body) []))
          (Term.add_tfrees (Thm.term_of body) [])) "definition has hidden type variables"
        val _ = require (not (Symtab.defined (!used_constants) (name_key n))) "definition follows constant use"
        fun existing c =
          let val lhs = cterm (instantiate_constant c (Thm.typ_of_cterm body))
          in (c, evidence [] (cterm (HOLogic.mk_eq (Thm.term_of lhs, Thm.term_of body)))) end
        fun create () =
          let
            val _ = require declarations "unmapped defined constant"
            val binding = Binding.name ("ot_def_" ^ encode (name_key n))
            val native = Local_Theory.full_name (ctxt ()) binding
            val _ = require (not (Sign.declared_const (current_theory ()) native)) "definition name collision"
            val ((_, (_, raw)), next) = Local_Theory.define
              ((binding, NoSyn), ((Thm.def_binding binding, []), Thm.term_of body)) (ctxt ())
            (* Expand only local definition aliases. Keep the locale's fixed
               parameters and assumptions in their original context. *)
            val outer = Proof_Context.transfer (Proof_Context.theory_of next) initial_ctxt
            val proof = Local_Defs.export next outer raw |> #2 |> to_obj
            val lhs = Thm.term_of (#1 (Thm.dest_binop (conclusion proof)))
            val next' = register_scoped (fn phi => Scoped.map (fn (ps, ds, fs) =>
              (ps, Symtab.update_new (name_key n, Morphism.term phi lhs) ds,
                Thm.add_thm (Morphism.thm phi proof) fs))) next
            val _ = current := next'
          in (Defined lhs, proof) end
        val result = case find_constant n of SOME c => existing c | NONE => create ()
        val _ = used_constants := Symtab.update (name_key n, ()) (!used_constants)
      in result end
    fun execute cmd =
      (if !version = 5 andalso member (op =) ["hdTl", "sym", "trans", "proveHyp", "defineConstList", "pragma"] cmd
       then error "command requires article version 6" else ();
       case cmd of
         "version" => (require (!count = 2 andalso !stack_size = 1) "misplaced version";
           let val v = number () in require (v = 5 orelse v = 6) "unsupported article version"; version := v end)
       | "pop" => ignore (pop ())
       | "nil" => push (L (0, []))
       | "cons" => (case pop () of L (n, xs) =>
           (require (n < max_nodes) "list size limit"; let val x = pop () in push (L (n + 1, x :: xs)) end)
           | _ => error "expected list")
       | "hdTl" => (case pop () of L (n, x :: xs) => (push x; push (L (n - 1, xs)))
           | _ => error "expected nonempty list")
       | "def" => let val k = number () val x = pop ()
           in require (Inttab.defined (!dictionary) k orelse Inttab.size (!dictionary) < max_objects) "dictionary limit";
             dictionary := Inttab.update (k, x) (!dictionary); push x end
       | "ref" => let val k = number () in push (the (Inttab.lookup (!dictionary) k)
           handle Option => error "undefined dictionary key") end
       | "remove" => let val k = number () val x = the (Inttab.lookup (!dictionary) k)
             handle Option => error "undefined dictionary key"
           in dictionary := Inttab.delete k (!dictionary); push x end
       | "pragma" => (case pop () of Q ("opentheory" :: "extended" :: _) => error "extended article is not standard OpenTheory"
           | L (_, Q ("opentheory" :: "extended" :: _) :: _) => error "extended article is not standard OpenTheory"
           | _ => ())
       | "typeOp" => let val n = name () val c = lookup builtin_types type_maps n "type operator"
           in used_types := Symtab.update (name_key n, ()) (!used_types); push (O c) end
       | "opType" => let val args = map (fn Y t => t | _ => error "expected type list") (list ())
             val c = case pop () of O c => c | _ => error "expected type operator"
             val ty = Type (c, args)
           in check_type ty;
             let val expanded = Thm.typ_of (Thm.ctyp_of (ctxt ()) ty)
             in check_type expanded; push (Y expanded) end end
       | "varType" => push (Y (TFree (tname (global (name ())), \<^sort>\<open>type\<close>)))
       | "const" => let val n = name () val c = constant n
           in used_constants := Symtab.update (name_key n, ()) (!used_constants); push (C c) end
       | "constTerm" => let val ty = typ () val c = case pop () of C c => c | _ => error "expected constant"
           in pterm (cterm (instantiate_constant c ty)) end
       | "var" => let val ty = typ () val n = global (name ())
             val _ = require (not (Variable.is_fixed (ctxt ()) (vname n))) "article variable collides with fixed parameter"
           in push (V (cterm (Free (vname n, ty)))) end
       | "varTerm" => pterm (variable ())
       | "appTerm" => let val x = term () val f = term () in pterm (Thm.apply f x) end
       | "absTerm" => let val b = term () val x = variable () in pterm (Thm.lambda x b) end
       | "refl" => pthm [] (to_obj (Thm.reflexive (term ())))
       | "assume" => let val t = term () in pthm [t] (Thm.assume (mk_trueprop t)) end
       | "betaConv" => let val t = term ()
           val _ = case Thm.term_of t of Abs _ $ _ => () | _ => error "betaConv expects a beta redex"
           in pthm [] (to_obj (Thm.beta_conversion false t)) end
       | "absThm" => let val th = theorem () val x = variable ()
           in pthm (#hypotheses th)
             (to_obj (Thm.abstract_rule (fst (dest_Free (Thm.term_of x))) x (to_meta (#proof th)))) end
       | "appThm" => binary (fn a => fn b => to_obj (Thm.combination (to_meta a) (to_meta b)))
       | "eqMp" => binary eq_mp
       | "deductAntisym" => let val b = theorem () val a = theorem ()
           in pthm (remove_hyp (#proof b) (#hypotheses a) @ remove_hyp (#proof a) (#hypotheses b))
             (antisym (#proof a) (#proof b)) end
       | "sym" => let val a = theorem ()
           in pthm (#hypotheses a) (to_obj (Thm.symmetric (to_meta (#proof a)))) end
       | "trans" => binary (fn a => fn b => to_obj (Thm.transitive (to_meta a) (to_meta b)))
       | "proveHyp" => let val b = theorem () val a = theorem ()
           in pthm (#hypotheses a @ remove_hyp (#proof a) (#hypotheses b))
             (Thm.implies_elim (Thm.implies_intr (Thm.cprop_of (#proof a)) (#proof b)) (#proof a)) end
       | "subst" =>
           let
             val th = theorem ()
             val (tys, ts) = case list () of [L (_, a), L (_, b)] => (a, b)
               | _ => error "subst expects two lists"
             fun type_pair (L (_, [Q n, Y ty])) = ((tname (global n), \<^sort>\<open>type\<close>), Thm.ctyp_of (ctxt ()) ty)
               | type_pair _ = error "bad type substitution"
             fun term_pair (L (_, [V x, T t])) =
                   (require (Thm.typ_of_cterm x = Thm.typ_of_cterm t) "substitution type mismatch";
                    (dest_Free (Thm.term_of x), t))
               | term_pair _ = error "bad term substitution"
             val pairsT = map type_pair tys
             val pairs = map term_pair ts
             val _ = require (not (has_duplicates (op =) (map #1 pairsT))) "duplicate type substitution"
             val _ = require (not (has_duplicates (op =) (map #1 pairs))) "duplicate term substitution"
             fun instantiate proof = proof
               |> Thm.instantiate_frees (TFrees.make pairsT, Frees.empty)
               |> Thm.instantiate_frees (TFrees.empty, Frees.make pairs)
             val hs = map (conclusion o instantiate o Thm.assume o mk_trueprop) (#hypotheses th)
           in pthm hs (instantiate (#proof th)) end
       | "axiom" => let val goal = term () val hs = hyps () in pthm hs (evidence hs goal) end
       | "thm" =>
           let val goal = term () val hs = hyps () val th = theorem ()
             val _ = require (same (conclusion (#proof th), goal)) "published conclusion mismatch"
             val _ = require (eq_set same (#hypotheses th, hs))
               "published hypotheses mismatch"
           in results := verify {proof = clean (#proof th), hypotheses = hs} :: !results end
       | "defineConst" =>
           let val body = term () val n = name ()
             val (c, th) = new_definition n body
           in push (C c); pthm [] th end
       | "defineConstList" =>
           let
             val th = theorem ()
             fun pair (L (_, [Q n, V x])) = (n, x)
               | pair _ = error "bad constant definition pair"
             val pairs = map pair (list ())
             val variables = map (Thm.term_of o #2) pairs
             val names = map (name_key o #1) pairs
             val _ = require (not (has_duplicates (op =) names) andalso
               not (has_duplicates (op aconv) variables)) "duplicate constant definition"
             val _ = require (length pairs = length (#hypotheses th)) "definition hypotheses mismatch"
             val _ = require (forall (fn v => member (op aconv) variables (Free v) orelse fixed (Free v))
               (Term.add_frees (Thm.prop_of (#proof th)) [])) "definition has extra conclusion variables"
             fun define (n, x) =
               let
                 val candidates = map (HOLogic.dest_eq o Thm.term_of) (#hypotheses th)
                 val rhs = case find_first (fn (l, _) => l aconv Thm.term_of x) candidates of
                   SOME (_, r) => r | NONE => error "definition variable has no equation"
                 val (c, proof) = new_definition n (cterm rhs)
                 val value = cterm (instantiate_constant c (Thm.typ_of_cterm x))
               in (c, (dest_Free (Thm.term_of x), value), proof) end
             val defined = map define pairs
             val th' = Thm.instantiate_frees (TFrees.empty, Frees.make (map #2 defined)) (#proof th)
             val result = fold (fn (_, _, p) => fn q =>
               Thm.implies_elim (Thm.implies_intr (Thm.cprop_of p) q) p) defined th'
             val _ = require (subset (Thm.hyps_of result) (ambient (ctxt ()))) "definition leaves hypotheses"
             val _ = List.app (fn n => used_constants := Symtab.update (n, ()) (!used_constants)) names
           in push (L (length defined, map (C o #1) defined)); pthm [] result end
       | "defineTypeOp" =>
           let
             val witness_sequent = theorem ()
             val witness = #proof witness_sequent
             val parameters = map (fn Q n => global n | _ => error "expected type variable name") (list ())
             val rep_name = name ()
             val abs_name = name ()
             val ty_name = name ()
             val _ = require (not (has_duplicates (op =) parameters)) "duplicate type parameter"
             val _ = require (null (#hypotheses witness_sequent) andalso null (Thm.hyps_of witness)) "type witness has hypotheses"
             val (predicate, value) = Thm.dest_comb (conclusion witness)
             val P = Thm.term_of predicate
             val _ = require (null (Term.add_frees P [])) "type predicate has free term variables"
             val params = map (fn n => TFree (tname n, \<^sort>\<open>type\<close>)) parameters
             val actual = Term.add_tfrees P []
             val _ = require (length actual = length params andalso
               forall (fn t => member (op =) params (TFree t)) actual) "type parameter coverage mismatch"
             val _ = require (not (Symtab.defined (!used_types) (name_key ty_name)) andalso
               not (Symtab.defined (!used_constants) (name_key abs_name)) andalso
               not (Symtab.defined (!used_constants) (name_key rep_name)) andalso abs_name <> rep_name)
               "type definition follows symbol use"
             val native = lookup builtin_types type_maps ty_name "defined type"
             val abs_native = lookup builtin_consts const_maps abs_name "abstraction constant"
             val rep_native = lookup builtin_consts const_maps rep_name "representation constant"
             val A = Thm.typ_of (Thm.ctyp_of (ctxt ()) (Type (native, params)))
             val R = Thm.typ_of_cterm value
             val abs = Const (abs_native, R --> A)
             val rep = Const (rep_native, A --> R)
             val a = Free (vname "a", A)
             val r = Free (vname "r", R)
             val ar = abs $ (rep $ a)
             val ra = HOLogic.mk_eq (rep $ (abs $ r), r)
             val first = if !version = 6 then
               HOLogic.mk_eq (Term.lambda a ar, Term.lambda a a) else HOLogic.mk_eq (ar, a)
             val second = if !version = 6 then
               HOLogic.mk_eq (Term.lambda r ra, Term.lambda r (P $ r)) else HOLogic.mk_eq (P $ r, ra)
             val p = evidence [] (cterm first)
             val q = evidence [] (cterm second)
             val _ = used_types := Symtab.update (name_key ty_name, ()) (!used_types)
             val _ = used_constants := fold (fn n => Symtab.update (name_key n, ()))
               [abs_name, rep_name] (!used_constants)
           in push (O native); push (C (Native abs_native)); push (C (Native rep_native)); pthm [] p; pthm [] q end
       | _ => error ("unknown article command " ^ quote cmd))
    fun loop offset =
      case token text offset of NONE => () | SOME (start, (tok, next)) =>
        let
          val _ = count := !count + 1
          val _ = require (!count <= max_commands) "article command limit"
          val action = fn () => case tok of Number n => push (N n) | Name n => push (Q n) | Command c => execute c
          val _ = (case Exn.capture action () of Exn.Res () => ()
            | Exn.Exn exn => if Exn.is_interrupt exn then Exn.reraise exn
              else error ("article command " ^ string_of_int (!count) ^ " at byte " ^ string_of_int start ^
                ": " ^ Runtime.exn_message exn))
        in loop next end
    val _ = List.app (ignore o clean) (builtin_facts @ mapped_facts)
    val _ = List.app (ignore o local_evidence (ctxt ())) (#3 (scoped (ctxt ())))
    val _ = loop 0
    val _ = require (!stack_size = 0) "article leaves objects on the stack"
  in (rev (!results), ctxt ()) end

fun read ctxt text = map #proof (#1 (replay false ctxt text))


structure Imports = Theory_Data
(
  type T = (Path.T * SHA1.digest * string list) list
  val empty = []
  fun merge (xs, ys) = Library.merge (op =) (xs, ys)
)

fun import_file (file: Token.file) ctxt =
  let
    val (thms, ctxt') = replay true ctxt (cat_lines (#lines file))
    val _ = require (not (null thms)) "article publishes no theorems"
    val offset = fold (fn (_, _, names) => fn n => n + length names)
      (Imports.get (Proof_Context.theory_of ctxt')) 0
    fun publish (i, {proof, hypotheses}) context =
      let
        val name = "ot_import_" ^ string_of_int (offset + i + 1)
        val closed = fold_rev (Thm.implies_intr o mk_trueprop) hypotheses proof
        val inner = context
          |> Variable.add_fixes_direct (Variable.add_free_names context (Thm.prop_of closed) [])
          |> Variable.declare_term (Thm.prop_of closed)
        val [exported] = Variable.export inner context [closed]
        val ((full_name, _), next) = Local_Theory.note ((Binding.name name, []), [exported]) context
      in (full_name, next) end
    val (names, ctxt'') = fold_map publish (map_index I thms) ctxt'
    val _ = writeln ("opentheory_import: Isabelle2025-2: " ^ string_of_int (length names) ^ " checked exports")
  in Local_Theory.background_theory (Imports.map (cons (#src_path file, #digest file, names))) ctxt'' end

val _ = Outer_Syntax.command \<^command_keyword>\<open>opentheory_article\<close>
  "replay a standard OpenTheory article with checked Isabelle mappings"
  (Resources.provide_parse_file >> (fn files => Toplevel.local_theory NONE NONE (fn ctxt =>
    let val (file, ctxt') = Local_Theory.background_theory_result files ctxt
    in import_file file ctxt' end)))

end
