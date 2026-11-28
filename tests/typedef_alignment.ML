(* Checked renaming and fail-closed native typedef schema alignment. *)
local
  val thy = Thy_Info.get_theory "Bridge_Phantom_Typedef.Phantom_Typedef";
  val [(global, local_info)] = Typedef.get_info_global thy "Phantom_Typedef.bridge_phantom";
  val parameters = #2 (dest_Type (#abs_type global));
  val axiom = Thm.axiom thy (#axiom_name global);
  val original = #inhabited local_info;
  val [variable as (_, sort)] = Term.add_tvars (Thm.prop_of original) [];
  val renamed = Thm.instantiate
    (TVars.make [(variable, Thm.global_ctyp_of thy (TVar (("'independent", 7), sort)))],
      Vars.empty) original;
  val aligned = Bridge_Derivation_Audit.align_typedef thy parameters axiom renamed;
  val _ = if Term.add_tfrees (Thm.prop_of aligned) [] = [("'b", sort)] andalso
      null (Term.add_tvars (Thm.prop_of aligned) []) andalso null (Thm_Deps.all_oracles [aligned])
    then () else error "Native typedef witness renaming failed";
  val concrete = (aligned RS Global_Theory.get_thm thy "Hilbert_Choice.someI_ex") |> Thm.strip_shyps;
  val (header, _, _) = XML.Decode.triple
    (XML.Decode.list (XML.Decode.pair XML.Decode.string Term_XML.Decode.sort))
    XML.Decode.self XML.Decode.self (Bridge_Derivation_Audit.typedef_proposition thy concrete);
  val _ = if header = [("'b", sort)] then () else error "Concrete witness encoding renamed the native parameter";
  fun refuses label f =
    (case Exn.capture f () of Exn.Exn _ => () | _ => error ("Accepted invalid typedef " ^ label));
  val _ = refuses "duplicate identity" (fn () =>
    Bridge_Derivation_Audit.align_typedef thy (hd parameters :: parameters) axiom original);
  val _ = refuses "missing parameter" (fn () =>
    Bridge_Derivation_Audit.align_typedef thy (tl parameters) axiom original);
  val _ = refuses "changed sort" (fn () =>
    Bridge_Derivation_Audit.align_typedef thy
      [hd parameters, TFree ("'b", ["Finite_Set.finite"]), List.last parameters] axiom original);
  val _ = refuses "different proposition" (fn () =>
    Bridge_Derivation_Audit.align_typedef thy parameters axiom (Global_Theory.get_thm thy "HOL.TrueI"));
in
  val _ = writeln "Typedef alignment: checked renaming, exact schema, sorts and refusal cases passed";
end;
