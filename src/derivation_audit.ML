(* Read-only audit of an existing session heap. Ordinary theory exports omit
   oracle digests and typedef witnesses. Keep this private file format paired
   with derivation_audit.scala; it is not an article or a proof certificate. *)
structure Bridge_Derivation_Audit =
struct

(* The same normalization as Isabelle2025-2's Export_Theory.encode_thm. *)
fun standard_proposition thy extra_shyps raw_prop =
  let
    val {typargs, args, prop, ...} =
      ZTerm.standard_vars Name.context (ZTerm.zterm_of thy raw_prop, NONE);
    val is_free = not o Name.is_declared Name.context;
    val args' = filter (is_free o #1) args;
    val typargs' = filter (is_free o #1) typargs;
    val used = fold (Name.declare o #1) typargs' Name.context;
    val sorts = Name.invent_types used extra_shyps;
    open XML.Encode;
  in triple (list (pair string Term_XML.Encode.sort))
    (list (pair string ZTerm.encode_ztyp)) (ZTerm.encode_zterm {typed_vars = true})
    (sorts @ typargs', args', prop)
  end;

fun proposition thy raw_thm =
  let val thm = raw_thm |> Thm.check_hyps (Context.Theory thy)
    |> Thm.strip_shyps |> Thm.unconstrainT |> Thm.strip_shyps
  in standard_proposition thy (Thm.extra_shyps thm) (Thm.full_prop_of thm) end;

val digest = SHA1.rep o SHA1.digest o YXML.string_of_body;

(* Keep the typedef's native parameter identities before standard_vars renames
   schematic variables independently. Match the whole nonemptiness schema, not
   just the representation type, and allow only injective, sort-exact renaming. *)
fun align_typedef thy parameters raw_axiom raw_thm =
  let
    val params = map dest_TFree parameters;
    val _ = if length (distinct (op =) (map #1 params)) = length params then ()
      else error "Ambiguous native typedef parameters";
    fun native ((name, index), _) =
      if index <> 0 then error "Schematic native typedef parameter index"
      else (case AList.lookup (op =) params name of
        SOME sort => Thm.global_ctyp_of thy (TFree (name, sort))
      | NONE => error ("Unlisted native typedef parameter: " ^ name));
    val axiom = Thm.instantiate
      (TVars.make (map (fn v => (v, native v)) (Term.add_tvars (Thm.prop_of raw_axiom) [])),
        Vars.empty) raw_axiom;
    val premises = Logic.strip_imp_prems (Thm.prop_of axiom);
    fun constraint premise =
      let val (T, cls) = Logic.dest_of_class premise
      in if member (op =) parameters T andalso Sign.of_sort thy (T, [cls]) then ()
        else error "Native typedef axiom has a foreign sort constraint" end;
    val _ = app constraint (take (length premises - 1) premises);
    val target = List.last premises;
    val thm = Thm.varifyT_global raw_thm;
    val (types, terms) = Thm.match (Thm.cprop_of thm, Thm.global_cterm_of thy target);
    val _ = if Vars.is_empty terms then () else error "Term substitution in typedef witness alignment";
    fun renaming ((_, sort), ctyp) =
      (case Thm.typ_of ctyp of
        TFree (name, target_sort) =>
          if member (op =) params (name, target_sort) andalso
            Sign.minimize_sort thy sort = Sign.minimize_sort thy target_sort
          then (name, target_sort)
          else error "Typedef witness parameter sort mismatch"
      | _ => error "Nonvariable typedef witness parameter alignment");
    val targets = map renaming (TVars.dest types);
    val _ = if length (distinct (op =) targets) = length targets then ()
      else error "Noninjective typedef witness parameter alignment";
    val aligned = Thm.instantiate (types, Vars.empty) thm;
    val _ = if Thm.prop_of aligned aconv target then ()
      else error "Typedef witness differs from native nonemptiness schema";
  in aligned end;

(* The general export normalizer also variants existing free names. After the
   checked alignment, encode these identities directly instead. Native typedef
   predicates are closed in term variables; the concrete witness shares that
   property. Refuse anything that would need another generalization pass. *)
fun typedef_proposition thy thm =
  let
    val prop = Thm.full_prop_of thm;
    val _ = if null (Term.add_tvars prop []) andalso null (Term.add_vars prop []) andalso
      null (Term.add_frees prop []) andalso null (Thm.extra_shyps thm) then ()
      else error "Unaligned variables or sort hypotheses in concrete typedef witness";
    val types = TFrees.list_set (TFrees.build (TFrees.add_tfrees prop));
    open XML.Encode;
  in triple (list (pair string Term_XML.Encode.sort))
    (list (pair string ZTerm.encode_ztyp)) (ZTerm.encode_zterm {typed_vars = true})
    (types, [], ZTerm.zterm_of thy prop)
  end;

fun write path =
  let
    val started = Time.now ();
    (* Share transitive results by proof-node identity. Unlike repeatedly calling
       all_oracles, this visits each proof body only once across the session. *)
    val cache = Unsynchronized.ref (Inttab.empty: string list Inttab.table);
    fun body_oracles (PBody {oracles, thms, ...}) =
      fold (union (op =) o node_oracles) thms (map (#1 o #1) oracles)
      |> sort_distinct string_ord
    and node_oracles (i, node) =
      (case Inttab.lookup (!cache) i of
        SOME names => names
      | NONE =>
          let val names = body_oracles (Future.join (Proofterm.thm_node_body node))
          in cache := Inttab.update (i, names) (!cache); names end);
    val oracles = body_oracles o Thm.proof_body_of;

    fun theorem thy (id: Proofterm.thm_id, (name, _)) =
      let
        val thm = Global_Theory.get_thm_name thy (name, Position.none);
        val hash = digest (proposition thy thm);
        val names = oracles thm;
        val verify = OS.Process.getEnv "BRIDGE_AUDIT_VERIFY" = SOME "1";
        val selected = not (null names) orelse
          member (op =) ["Fields.division_ring_class.inverse_zero", "Transcendental.exp_add",
            "Transcendental.ln_0", "NthRoot.real_sqrt_minus"] (Thm_Name.print name) orelse
          String.isSuffix ".independent" (Thm_Name.print name);
        val _ = if verify andalso selected then
          let val expected = Thm_Deps.all_oracles [thm] |> map (#1 o #1) |> sort_distinct string_ord
          in if names = expected then () else error ("Oracle audit mismatch: " ^ Thm_Name.print name) end
          else ();
      in (Thm_Name.print name, (#serial id, (hash, names))) end;

    fun witnesses thy =
      let
        val parents = map Sign.type_space (Theory.parents_of thy);
        val types = Sign.logical_types thy |> filter (fn name =>
          not (exists (fn space => Name_Space.declared space name) parents));
        val infos = maps (fn n => map (pair n) (Typedef.get_info_global thy n)) types;
        fun witness (name, (global, local_info)) =
          let
            val thm = #inhabited local_info;
            val native_axiom = Thm.axiom thy (#axiom_name global);
            val axiom = Thm.prop_of native_axiom;
            val axiom_hash = digest (standard_proposition thy [] axiom);
            (* OpenTheory asks for P t, whereas Typedef keeps existence.
               The fixed HOL choice foundation supplies the concrete SOME
               witness without changing the native existence certificate. *)
            val choice_thy = Thy_Info.get_theory "HOL.Hilbert_Choice";
            (* A user's typedef may import Typedef without Hilbert_Choice.
               Join only in this private, unregistered audit context before
               applying the fixed choice foundation; preserve the native
               typedef's original source and existence statement. *)
            val witness_thy = if Context.subthy (choice_thy, thy) then thy
              else if Context.subthy (thy, choice_thy) then choice_thy
              else Theory.begin_theory ("Bridge_Typedef_Audit", Position.none)
                [thy, choice_thy] |> Theory.end_theory;
            val aligned = align_typedef thy (#2 (dest_Type (#abs_type global))) native_axiom thm;
            val concrete = (Thm.transfer witness_thy aligned RS
              Thm.transfer witness_thy (Global_Theory.get_thm choice_thy "Hilbert_Choice.someI_ex"))
              |> Thm.strip_shyps;
            val concrete_thy = Thm.theory_of_thm concrete;
            val concrete_prop = typedef_proposition concrete_thy concrete;
            val deps = Thm_Deps.thm_deps concrete_thy [thm, concrete] |> map (Thm_Name.print o #2);
            val names = union (op =) (oracles thm) (oracles concrete) |> sort_distinct string_ord;
          in (#axiom_name global, (name, (axiom_hash,
            (proposition thy thm, (concrete_prop, (names, deps)))))) end;
      in map witness infos end;

    fun sort_witnesses thy =
      let
        val algebra = #2 o #classes o Type.rep_tsig o Sign.tsig_of;
        val {classrel, arities} = Sorts.dest_algebra
          (map algebra (Theory.parents_of thy)) (algebra thy);
        fun witness key expected raw_thm =
          let
            val checked = raw_thm |> Thm.check_hyps (Context.Theory thy) |> Thm.strip_shyps;
            val (T, c) = Logic.dest_of_class (Logic.varify_global expected);
            (* Isabelle stores class/arity proofs with their sorts turned into
               premises. Reconstruct the exported constrained proposition by
               its checked membership rule; audit both derivations. *)
            val thm = Thm.of_class (Thm.global_ctyp_of thy T, c) |> Thm.strip_shyps;
            val actual = standard_proposition thy [] (Thm.full_prop_of thm);
            val expected_body = standard_proposition thy [] (Logic.varify_global expected);
            val hash = digest expected_body;
            val _ = if digest actual = hash then ()
              else error ("Sort witness differs from native export: " ^ #1 (#2 key) ^
                "\nactual: " ^ Syntax.string_of_term_global thy (Thm.full_prop_of thm) ^
                "\nexpected: " ^ Syntax.string_of_term_global thy (Logic.varify_global expected));
            (* A relation is an explicit implication over an unsorted type.
               An arity retains its sorted argument scheme. *)
            val prop = if #1 key = "classrel" then proposition thy checked else actual;
            val deps = Thm_Deps.thm_deps thy [thm, checked] |> map (Thm_Name.print o #2);
            val names = union (op =) (oracles thm) (oracles checked) |> sort_distinct string_ord;
          in (key, (hash, (prop, (names, deps)))) end;
        val relations = maps (fn (c, cs) => map (pair c) cs) classrel;
      in
        map (fn r as (sub, sup) => witness ("classrel", (sub, ([], sup)))
          (Logic.mk_classrel r) (Thm.the_classrel thy r)) relations @
        map (fn a as (name, domain, target) => witness ("arity", (name, (domain, target)))
          (Logic.mk_arity a) (Thm.the_arity thy a)) arities
      end;

    fun theory name =
      let val thy = Thy_Info.get_theory name in
        (Context.theory_long_name thy,
          (map (theorem thy) (Global_Theory.dest_thm_names thy), witnesses thy, sort_witnesses thy))
      end;
    val entries = map theory (Thy_Info.get_names ());
    open XML.Encode;
    val thms = list (pair string (pair int (pair string (list string))));
    val witnesses = list (pair string (pair string (pair string
      (pair self (pair self (pair (list string) (list string)))))));
    val sort_key = pair string (pair string (pair (list Term_XML.Encode.sort) string));
    val sorts = list (pair sort_key (pair string (pair self (pair (list string) (list string)))));
    (* Version the private cache: pre-alignment concrete witnesses are stale. *)
    val encode = triple int string (list (pair string (triple thms witnesses sorts)));
    val body = encode (2, getenv "ISABELLE_NAME", entries);
    val _ = File.write path (YXML.string_of_body body);
    val seconds = Time.toReal (Time.- (Time.now (), started));
    val _ = writeln ("Derivation audit: " ^ string_of_int (length entries) ^
      " theories, " ^ Real.fmt (StringCvt.FIX (SOME 3)) seconds ^ " s");
  in () end;

end;

val _ =
  (case OS.Process.getEnv "BRIDGE_AUDIT_OUTPUT" of
    SOME path => Bridge_Derivation_Audit.write (Path.explode path)
  | NONE => error "BRIDGE_AUDIT_OUTPUT is required");
