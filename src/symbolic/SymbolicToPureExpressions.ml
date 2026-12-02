open Pure
open PureUtils
open InterpUtils
open SymbolicToPureCore
open SymbolicToPureTypes
open SymbolicToPureValues
open SymbolicToPureAbs

(** The local logger *)
let log = Logging.symbolic_to_pure_expressions_log

let translate_fn_ptr_kind (ctx : bs_ctx) (id : A.fn_ptr_kind) : fn_ptr_kind =
  match id with
  | T.Fun fun_id -> FunId fun_id
  | TraitMethod (trait_ref, method_id) ->
      let trait_ref =
        translate_fwd_trait_ref (Some ctx.span) ctx.decls_ctx trait_ref
      in
      TraitMethod (trait_ref, method_id)

(* Introduce variables for the backward functions.

   We may filter the region group ids. *)
let fresh_back_vars_for_current_fun (ctx : bs_ctx) : bs_ctx * fvar option list =
  (* We lookup the LLBC definition in an attempt to derive pretty names
     for the backward functions. *)
  let back_var_names =
    (* TODO: it's annoying that we have to recompute the regions hierarchy.
       Charon should do it for us. *)
    let regions_hierarchy =
      RegionsHierarchy.compute_regions_hierarchy_for_sig (Some ctx.span)
        ctx.decls_ctx.crate ctx.decls_ctx.type_ctx.type_infos
        (LlbcAstUtils.bound_fun_sig_of_decl ctx.fun_decl)
    in
    List.map
      (fun (gid, _) ->
        let rg = RegionGroupId.nth regions_hierarchy gid in
        let region_names =
          List.map
            (fun (r : T.region) ->
              match r with
              | RVar (Free rid) ->
                  (T.RegionId.nth ctx.fun_decl.generics.regions rid).name
              | RStatic -> Some "'static"
              | _ -> [%internal_error] ctx.span)
            rg.regions
        in
        let name =
          match region_names with
          | [] -> "back"
          | [ Some r ] -> "back" ^ r
          | _ ->
              (* Concatenate all the region names *)
              "back"
              ^ String.concat "" (List.filter_map (fun x -> x) region_names)
        in
        Some name)
      (RegionGroupId.Map.bindings ctx.sg.fun_ty.back_sg)
  in
  let back_vars =
    List.combine back_var_names (compute_back_tys ctx.sg.fun_ty)
  in
  let back_vars =
    List.map
      (fun (name, ty) ->
        match ty with
        | None -> None
        | Some ty ->
            (* If the type is not an arrow type, don't use the name "back"
               (it is a backward function with no inputs, that is to say a
               value) *)
            let name = if is_arrow_ty ty then name else None in
            Some (name, ty))
      back_vars
  in
  (* If there is one backward function or less, we use the name "back"
     (there is no point in using the lifetime name, and it makes the
     code generation more stable) *)
  let num_back_vars = List.length (List.filter_map (fun x -> x) back_vars) in
  let back_vars =
    if num_back_vars = 1 then
      List.map
        (Option.map (fun (name, ty) -> (Option.map (fun _ -> "back") name, ty)))
        back_vars
    else back_vars
  in
  fresh_opt_vars back_vars ctx

(** Add meta-information to an expression *)
let mk_emeta_symbolic_assignments (vars : fvar list) (values : texpr list)
    (e : texpr) : texpr =
  let var_values = List.combine (List.map mk_texpr_from_fvar vars) values in
  if var_values <> [] then mk_emeta (SymbolicAssignments var_values) e else e

(** Derive naming information from a context.

    We explore the LLBC context and look in which bindings the symbolic values
    appear: we use this information to derive naming information. *)
let eval_ctx_to_symbolic_assignments_info (ctx : bs_ctx) (ectx : C.eval_ctx) :
    (fvar * string) list =
  let info : (fvar * string) list ref = ref [] in
  let push_info fv name = info := (fv, name) :: !info in
  let shared_loans = (fst (compute_ctx_ids ectx)).shared_loans_to_values in
  let visitor =
    object (self)
      inherit [_] C.iter_eval_ctx

      method! visit_env_elem _ ee =
        match ee with
        | EBinding (BVar { index = _; name = Some name }, v) ->
            self#visit_tvalue name v
        | _ -> () (* Ignore *)

      method! visit_value name v =
        match v with
        | VLiteral _ | VBottom -> ()
        | VBorrow (VSharedBorrow (bid, _) | VFrozenMutBorrow (bid, _)) ->
            let v = V.BorrowId.Map.find bid shared_loans in
            self#visit_tvalue name v
        | VBorrow (VMutBorrow (_, v)) | VLoan (VSharedLoan (_, v)) ->
            self#visit_tvalue name v
        | VSymbolic sv ->
            (* Translate the type *)
            let ty = ctx_translate_fwd_ty ctx sv.sv_ty in
            (* If the type is unit, do nothing *)
            if ty_is_unit ty then ()
            else
              (* Otherwise lookup the variable - note that the variable may
                 not be present in the context in case of error: we delegate
                 to the lookup function the task of raising an error if the user
                 wants to fail hard. *)
              Option.iter
                (fun (var : fvar) -> push_info var name)
                (lookup_var_for_symbolic_value sv.sv_id ctx)
        | _ -> ()
    end
  in
  (* Visit the context *)
  visitor#visit_eval_ctx "x" ectx;
  (* Return the computed information *)
  !info

let translate_error (span : Meta.span option) (msg : string) : texpr =
  { e = EError (span, msg); ty = TError }

(** Small helper.

    We use this to properly deconstruct the values given back by backward
    functions in the presence of enumerations. See
    [bs_ctx.mut_borrow_to_consumed] and [PureUtils.decompose_let_match]. *)
let decompose_let_match (ctx : bs_ctx) (pat : tpat) (bound : texpr) :
    bs_ctx * (tpat * texpr) =
  [%ltrace
    "- pat: " ^ tpat_to_string ctx pat ^ "\n- bound: "
    ^ texpr_to_string ctx bound];
  let span = ctx.span in
  let ctx = ref ctx in
  let refresh_var (var : fvar) =
    let ctx', var' = fresh_var var.basename var.ty !ctx in
    ctx := ctx';
    var'
  in
  (* Using [bs_ctx.mut_borrow_to_consumed] *)
  let get_default_expr (v : fvar) =
    (* We need to lookup the default values corresponding to
             each given back symbolic value *)
    match FVarId.Map.find_opt v.id !ctx.var_id_to_default with
    | Some e -> e
    | None ->
        (* This is a bug, but we might want to continue generating the model:
                 as an escape hatch, simply use the original variable (this will
                 lead to incorrect code of course) *)
        [%save_error] span
          ("Internal error: could not find variable. Please report an issue. \
            Debugging information:" ^ "\n- v.id: " ^ FVarId.to_string v.id
         ^ "\n- ctx.var_id_to_default: "
          ^ FVarId.Map.to_string None (texpr_to_string !ctx)
              !ctx.var_id_to_default
          ^ "\n");
        mk_texpr_from_fvar v
  in
  let pat, bound =
    PureUtils.decompose_let_match span refresh_var get_default_expr
      !ctx.type_ctx.type_decls pat bound
  in
  (!ctx, (pat, bound))

(** Compute the base name to use for the backward functions introduced by a call
    to [decl].

    We derive it from the name of the *model* of [decl], if it has one, as this
    is the name which appears in the generated code: for instance, we model
    [core::array::{[@T; @N]}::as_mut_slice] with [Array.to_slice_mut], and thus
    name the backward function [to_slice_mut_back] rather than
    [as_mut_slice_back]. We fall back to the last identifier of the Rust name if
    [decl] has no model.

    Remark: we can only look at the model name for the backends which use
    qualified names (i.e., Lean). The other backends flatten the paths by using
    [_] as a separator (e.g., the model above is called [array_to_slice_mut] in
    Coq), meaning we can not identify its last identifier. *)
let compute_back_fun_name (ctx : bs_ctx) (decl : LlbcAst.fun_decl) : string =
  let model_name =
    if Config.backend () <> Lean then None
    else
      match
        match_name_find_opt ctx.decls_ctx decl.item_meta.name
          (ExtractBuiltin.builtin_funs_map ())
      with
      | Some { extract_name; _ } ->
          Some (Collections.List.last (String.split_on_char '.' extract_name))
      | None -> None
  in
  match model_name with
  | Some name -> name
  | None -> (
      let name =
        LlbcAstUtils.strip_target_or_instantiated_suffix decl.item_meta.name
      in
      match Collections.List.last name with
      | PeIdent (s, _) -> s
      | PeImpl _ -> "impl"
      | PeBuiltin (b, _) -> TypesUtils.builtin_path_elem_ident b
      | _ ->
          (* We shouldn't get there *)
          [%craise] decl.item_meta.span "Unexpected")

(** The type of the values of one of several types [tys]: the right-nested sum
    of the types *)
let rec mk_sums_ty (span : Meta.span) (tys : ty list) : ty =
  match tys with
  | [] -> [%internal_error] span
  | [ ty ] -> ty
  | ty :: tys -> mk_sum_ty ty (mk_sums_ty span tys)

(** Inject a value of the [i]th type of [tys] in {!mk_sums_ty} *)
let rec mk_sums_inject (span : Meta.span) (tys : ty list) (i : int) (v : texpr) :
    texpr =
  match tys with
  | [] -> [%internal_error] span
  | [ _ ] ->
      [%sanity_check] span (i = 0);
      v
  | ty :: tys' ->
      if i = 0 then mk_sum_left_texpr span v (mk_sums_ty span tys')
      else mk_sum_right_texpr span ty (mk_sums_inject span tys' (i - 1) v)

(** Match a value of type {!mk_sums_ty}: [branches] give, for each type, a
    pattern for the values of this type and the expression to evaluate.

    The constructor patterns bind variables, which the branches destructure:
    Lean's [do] notation fails on some nested patterns ([duplicate binder]). *)
let rec mk_sums_match (ctx : bs_ctx) (scrut : texpr)
    (branches : (tpat * texpr) list) : texpr =
  match branches with
  | [] -> [%internal_error] ctx.span
  | [ (pat, e) ] -> [%add_loc] mk_closed_checked_let ctx false pat scrut e
  | (pat, e) :: branches' ->
      let rest_ty =
        mk_sums_ty ctx.span (List.map (fun ((p : tpat), _) -> p.ty) branches')
      in
      let ctx, rest = fresh_var None rest_ty ctx in
      let pat, e =
        match pat.pat with
        | POpen _ | PIgnored -> (pat, e)
        | _ ->
            let ctx, v = fresh_var None pat.ty ctx in
            ( mk_tpat_from_fvar None v,
              [%add_loc] mk_closed_checked_let ctx false pat
                (mk_texpr_from_fvar v) e )
      in
      let inl = mk_adt_pat scrut.ty (Some sum_left_id) [ pat ] in
      let inr =
        mk_adt_pat scrut.ty (Some sum_right_id) [ mk_tpat_from_fvar None rest ]
      in
      mk_switch __FILE__ __LINE__ ctx.span scrut
        (Match
           [
             close_branch ctx.span inl e;
             close_branch ctx.span inr
               (mk_sums_match ctx (mk_texpr_from_fvar rest) branches');
           ])

(** Substitute the free variables of an expression *)
let texpr_subst_fvars (subst : texpr FVarId.Map.t) (e : texpr) : texpr =
  let visitor =
    object
      inherit [_] map_expr

      method! visit_FVar _ fid =
        match FVarId.Map.find_opt fid subst with
        | Some e -> e.e
        | None -> FVar fid
    end
  in
  visitor#visit_texpr () e

(** The free variables an expression computes with: the variables which only
    appear in meta-information are not used *)
let texpr_get_used_fvars (e : texpr) : FVarId.Set.t =
  let vars = ref FVarId.Set.empty in
  let visitor =
    object
      inherit [_] iter_expr
      method! visit_fvar_id _ var_id = vars := FVarId.Set.add var_id !vars
      method! visit_emeta _ _ = ()
    end
  in
  visitor#visit_texpr () e;
  !vars

(** Remove the meta-information which mentions the variables [vars] *)
let texpr_remove_fvars_meta (vars : FVarId.Set.t) (e : texpr) : texpr =
  let mentions (e : texpr) : bool =
    not (FVarId.Set.disjoint (texpr_get_fvars e) vars)
  in
  let visitor =
    object
      inherit [_] map_expr as super

      method! visit_Meta env m e =
        let e = super#visit_texpr env e in
        match m with
        | Assignment (_, v, _) when mentions v -> e.e
        | SymbolicAssignments l ->
            Meta
              ( SymbolicAssignments
                  (List.filter
                     (fun (x, v) -> not (mentions x || mentions v))
                     l),
                e )
        | SymbolicPlaces l ->
            Meta
              ( SymbolicPlaces (List.filter (fun (x, _) -> not (mentions x)) l),
                e )
        | _ -> Meta (m, e)
    end
  in
  visitor#visit_texpr () e

(** Introduce the binders for the symbolic values [svl] output by a join or a
    loop exit, or input by a loop body, in their context [joined].

    A structure of the context whose leaves are all output symbolic values
    (reading through the borrows) is output as a single value: the branches
    deliver the structure and the next expression reads its fields, rather
    than the branches delivering the fields one by one.

    Return the variables binding the outputs, with the outputs. *)
let bind_outputs (ctx : bs_ctx) (joined : C.eval_ctx)
    (svl : V.symbolic_value list) : bs_ctx * (fvar * exit_output) list =
  let span = ctx.span in
  let out_ids =
    V.SymbolicValueId.Set.of_list
      (List.map (fun (sv : V.symbolic_value) -> sv.sv_id) svl)
  in
  (* The leaves of a structure, if they are all output symbolic values *)
  let rec leaves (v : V.tvalue) : V.symbolic_value list option =
    let v = ValuesUtils.unbox_tvalue span v in
    match v.value with
    | VSymbolic sv when V.SymbolicValueId.Set.mem sv.sv_id out_ids ->
        Some [ sv ]
    | VAdt { variant_id = None; fields } -> (
        match v.ty with
        | TAdt { builtin = None | Some TTuple; _ } ->
            let fields = List.map leaves fields in
            if List.mem None fields then None
            else Some (List.concat_map Option.get fields)
        | _ -> None)
    | VBorrow (VMutBorrow (_, bv)) | VLoan (VSharedLoan (_, bv)) -> leaves bv
    | VBorrow (VSharedBorrow (bid, _) | VFrozenMutBorrow (bid, _)) ->
        leaves (InterpBorrowsCore.ctx_lookup_shared_value span joined bid)
    | _ -> None
  in
  (* The structures whose fields the next expression reads with projections
     (see {!PureMicroPassesGeneral.simplify_decompose_struct}): the tuples and
     tuple structures would be destructured with a pattern instead *)
  let is_struct (v : V.tvalue) : bool =
    match (v.value, v.ty) with
    | VAdt { variant_id = None; _ }, TAdt { id; builtin = None; _ } ->
        not
          (!Config.dont_use_field_projectors
          || TypesUtils.type_decl_from_decl_id_is_tuple_struct
               ctx.type_ctx.type_infos id
             && not !Config.use_tuple_projectors)
    | _ -> false
  in
  (* Find the maximal structures whose leaves are distinct output symbolic
     values, and which share no leaves with each other *)
  let claimed = ref V.SymbolicValueId.Set.empty in
  let structs = ref [] in
  let rec find (v : V.tvalue) : unit =
    let v = ValuesUtils.unbox_tvalue span v in
    let struct_leaves = if is_struct v then leaves v else None in
    match struct_leaves with
    | Some (_ :: _ as l)
      when let ids = List.map (fun (sv : V.symbolic_value) -> sv.sv_id) l in
           let set = V.SymbolicValueId.Set.of_list ids in
           V.SymbolicValueId.Set.cardinal set = List.length ids
           && V.SymbolicValueId.Set.disjoint set !claimed ->
        claimed :=
          V.SymbolicValueId.Set.union !claimed
            (V.SymbolicValueId.Set.of_list
               (List.map (fun (sv : V.symbolic_value) -> sv.sv_id) l));
        structs := (v, l) :: !structs
    | _ -> (
        match v.value with
        | VAdt { fields; _ } -> List.iter find fields
        | VBorrow (VMutBorrow (_, bv)) | VLoan (VSharedLoan (_, bv)) -> find bv
        | VBorrow (VSharedBorrow (bid, _) | VFrozenMutBorrow (bid, _)) ->
            find (InterpBorrowsCore.ctx_lookup_shared_value span joined bid)
        | _ -> ())
  in
  List.iter
    (function
      | V.EBinding (_, v) -> find v
      | EAbs _ | EFrame -> ())
    joined.env;
  let structs = List.rev !structs in
  (* Bind the outputs, in the order of [svl]: a structure is bound at the
     position of its first leaf *)
  let index =
    V.SymbolicValueId.Map.of_list
      (List.mapi (fun i (sv : V.symbolic_value) -> (sv.sv_id, i)) svl)
  in
  let struct_of (sv : V.symbolic_value) : int option =
    List.find_index
      (fun (_, l) ->
        List.exists (fun (sv' : V.symbolic_value) -> sv'.sv_id = sv.sv_id) l)
      structs
  in
  let ctx, bound, _ =
    List.fold_left
      (fun (ctx, bound, bound_structs) (sv : V.symbolic_value) ->
        match struct_of sv with
        | None ->
            let ctx, var = fresh_var_for_symbolic_value sv ctx in
            let out = OutValue (V.SymbolicValueId.Map.find sv.sv_id index) in
            (ctx, (var, out) :: bound, bound_structs)
        | Some i when List.mem i bound_structs -> (ctx, bound, bound_structs)
        | Some i ->
            let v, l = List.nth structs i in
            let ctx, vars = fresh_vars_for_symbolic_values l ctx in
            let indices =
              FVarId.Map.of_list
                (List.map2
                   (fun (var : fvar) (sv : V.symbolic_value) ->
                     (var.id, V.SymbolicValueId.Map.find sv.sv_id index))
                   vars l)
            in
            let e = tvalue_to_texpr ctx joined v in
            let ctx, var = fresh_var None e.ty ctx in
            ( ctx,
              (var, OutStruct (var, e, indices)) :: bound,
              i :: bound_structs ))
      (ctx, [], []) svl
  in
  (ctx, List.rev bound)

(** The value of an output structure (see {!bind_outputs}) given the values of
    the output symbolic values: the variable binding the structure if the
    leaves are the variables its destructuring binds (for instance when a loop
    iteration continues with a structure it doesn't modify) *)
let out_struct_value (var : fvar) (e : texpr) (indices : int FVarId.Map.t)
    (values : texpr list) : texpr =
  if
    FVarId.Map.for_all
      (fun fid i ->
        match (List.nth values i).e with
        | FVar fid' -> fid' = fid
        | _ -> false)
      indices
  then mk_texpr_from_fvar var
  else texpr_subst_fvars (FVarId.Map.map (List.nth values) indices) e

(** Destructure the output structures (see {!bind_outputs}) in
    the next expression *)
let destructure_outputs (ctx : bs_ctx) (outputs : (fvar * exit_output) list)
    (next : texpr) : texpr =
  let rec to_pat (e : texpr) : tpat =
    match destruct_apps e with
    | { e = Qualif { id = AdtCons { variant_id = None; _ }; _ }; _ }, fields ->
        mk_adt_pat e.ty None (List.map to_pat fields)
    | { e = FVar fid; _ }, [] ->
        mk_tpat_from_fvar None (FVarId.Map.find fid ctx.fvars)
    | _ -> [%internal_error] ctx.span
  in
  List.fold_right
    (fun ((var : fvar), out) next ->
      match out with
      | OutValue _ -> next
      | OutStruct (_, e, _) ->
          [%add_loc] mk_closed_checked_let ctx false (to_pat e)
            (mk_texpr_from_fvar var) next)
    outputs next

(** Introduce free variables for the output abstractions of a join or a loop
    exit, or the input abstractions of a loop body, which have a continuation *)
let bind_output_abs (ctx : bs_ctx) (absl : V.abs list) :
    bs_ctx * fvar option list =
  (* Compute the type of the abstractions *)
  let abs_tys = List.map (abs_to_ty ctx) absl in
  let abs_tys, ignored =
    List.partition_map
      (fun (abs, ty) ->
        match ty with
        | Some ty -> Left (abs.V.abs_id, ty)
        | None -> Right abs.abs_id)
      (List.combine absl abs_tys)
  in
  (* Introduce free variables for the abs *)
  let ctx, fvars =
    List.fold_left_map
      (fun ctx (aid, ty) ->
        let ctx, fvar = fresh_var (Some "back") ty ctx in
        (ctx, (aid, fvar)))
      ctx abs_tys
  in
  (* Register the mapping from abs to free variable *)
  let ctx =
    let info =
      List.map
        (fun (aid, fv) ->
          (aid, { fvar = mk_texpr_from_fvar fv; can_fail = false }))
        fvars
    in
    {
      ctx with
      abs_id_to_info = V.AbsId.Map.add_list info ctx.abs_id_to_info;
      ignored_abs_ids = V.AbsId.Set.add_list ignored ctx.ignored_abs_ids;
    }
  in
  (ctx, List.map (fun (abs : V.abs) -> List.assoc_opt abs.abs_id fvars) absl)

(** The outputs of the exits of a loop which are inputs the loop doesn't modify:
    every iteration continues with the input itself, and every break to the exit
    outputs it. The exit outputs the value the loop receives.

    Return, for every exit, the map from the indices of those outputs to the
    indices of the inputs. *)
let loop_invariant_exit_values (loop : S.loop) :
    (S.loop_exit * int Collections.IntMap.t) list =
  let continues = ref [] in
  let breaks = ref [] in
  let visitor =
    object
      inherit [_] S.iter_expr as super

      method! visit_LoopContinue env ectx loop_id values absl =
        if loop_id = loop.loop_id then continues := values :: !continues;
        super#visit_LoopContinue env ectx loop_id values absl

      method! visit_LoopBreak env ectx loop_id exit values absl =
        if loop_id = loop.loop_id then breaks := (exit, values) :: !breaks;
        super#visit_LoopBreak env ectx loop_id exit values absl
    end
  in
  visitor#visit_expr () loop.loop_expr;
  let sv_id (v : V.tvalue) : V.SymbolicValueId.id option =
    match v.value with
    | VSymbolic sv -> Some sv.sv_id
    | _ -> None
  in
  let invariant_inputs =
    V.SymbolicValueId.Map.of_list
      (List.filter_map
         (fun (j, (sv : V.symbolic_value)) ->
           if
             List.for_all
               (fun values -> sv_id (List.nth values j) = Some sv.sv_id)
               !continues
           then Some (sv.sv_id, j)
           else None)
         (List.mapi (fun j sv -> (j, sv)) loop.input_svalues))
  in
  List.map
    (fun (exit : S.loop_exit_info) ->
      let breaks =
        List.filter_map
          (fun (e, values) -> if e = exit.exit then Some values else None)
          !breaks
      in
      let outputs =
        List.filter_map
          (fun k ->
            match breaks with
            | [] -> None
            | values :: _ ->
                Option.bind (sv_id (List.nth values k)) (fun id ->
                    match
                      V.SymbolicValueId.Map.find_opt id invariant_inputs
                    with
                    | Some j
                      when List.for_all
                             (fun values -> sv_id (List.nth values k) = Some id)
                             breaks ->
                        Some (k, j)
                    | _ -> None))
          (List.init (List.length exit.exit_svalues) Fun.id)
      in
      (exit.exit, Collections.IntMap.of_list outputs))
    loop.exits

(** The outputs of a join or of a loop exit, bound by [values] and [absl], which
    the expression [next] after it reads: return them, and [next] without the
    meta-information mentioning the others *)
let select_read_outputs (values : (fvar * exit_output) list)
    (absl : fvar option list) (next : texpr) :
    (fvar * exit_output) list * fvar option list * texpr =
  let used = texpr_get_used_fvars next in
  let read_values, unread_values =
    List.partition
      (fun ((var : fvar), out) ->
        match out with
        | OutValue _ -> FVarId.Set.mem var.id used
        | OutStruct (_, _, indices) ->
            FVarId.Map.exists (fun fid _ -> FVarId.Set.mem fid used) indices)
      values
  in
  let read_abs =
    List.map
      (fun var ->
        Option.bind var (fun (var : fvar) ->
            if FVarId.Set.mem var.id used then Some var else None))
      absl
  in
  let unread =
    FVarId.Set.of_list
      (List.concat_map
         (fun ((var : fvar), out) ->
           match out with
           | OutValue _ -> [ var.id ]
           | OutStruct (_, _, indices) ->
               List.map fst (FVarId.Map.bindings indices))
         unread_values
      @ List.filter_map
          (fun (var, read) ->
            match (var, read) with
            | Some (var : fvar), None -> Some var.id
            | _ -> None)
          (List.combine absl read_abs))
  in
  (read_values, read_abs, texpr_remove_fvars_meta unread next)

let rec translate_expr (e : S.expr) (ctx : bs_ctx) : texpr =
  [%ldebug "e:\n" ^ bs_ctx_expr_to_string ctx e];
  match e with
  | S.Return (ectx, opt_v) ->
      (* We reached a return.
         Remark: we can't get there if we are inside a loop. *)
      translate_return ectx opt_v ctx
  | Panic -> translate_panic ctx
  | FunCall (call, e) -> translate_function_call call e ctx
  | EndAbs (ectx, abs, abs_level, e) ->
      translate_end_abs ectx abs abs_level e ctx
  | EvalGlobal (gid, generics, sv, e) ->
      translate_global_eval gid generics sv e ctx
  | Assertion (ectx, expected, v, e) ->
      translate_assertion ectx expected v e ctx
  | Expansion (p, sv, exp) -> translate_expansion p sv exp ctx
  | IntroSymbolic (ectx, p, sv, v, e) ->
      translate_intro_symbolic ectx p sv v e ctx
  | SubstituteAbsIds (eid, aids, e) ->
      translate_substitute_abs_ids ctx eid aids e
  | Meta (meta, e) -> translate_emeta meta e ctx
  | ForwardEnd (return_value, ectx, e, back_e) ->
      (* Translate the end of a function (this is introduced when we reach a
         [return] statement), as if we were returning from the function, then
         deliver the output to the return target *)
      let output = translate_forward_end return_value ectx e back_e ctx in
      deliver_return ctx output
  | Loop loop -> translate_loop loop ctx
  | Error (span, msg) -> translate_error span msg
  | LoopContinue (ectx, loop_id, input_values, input_abs) ->
      translate_continue_break ctx ExitLoopContinue ectx loop_id input_values
        input_abs
  | LoopBreak (ectx, loop_id, exit, input_values, input_abs) ->
      translate_continue_break ctx (ExitLoop exit) ectx loop_id input_values
        input_abs
  | Let lete -> translate_let ctx lete
  | Join (join_id, ectx, input_values, input_abs) ->
      translate_join ctx join_id ectx input_values input_abs
  | TargetDispatch (input_svs, targets) ->
      translate_target_dispatch input_svs targets ctx

and translate_panic (ctx : bs_ctx) : texpr = Option.get ctx.mk_panic

(** Translate a [TargetDispatch] node into a [get_target] call followed by an
    if-then-else chain dispatching on the target string.

    Generated pure code:
    {[
      let tgt ← get_target
      if tgt = "target1" then target1_fn args...
      else if tgt = "target2" then target2_fn args...
      else targetN_fn args...
    ]} *)
and translate_target_dispatch (input_svs : V.symbolic_value list)
    (targets : (string * T.fun_decl_ref) list) (ctx : bs_ctx) : texpr =
  let span = ctx.span in
  [%cassert] span
    (List.length targets >= 2)
    "TargetDispatchBody must have at least 2 targets";

  let str_ty = TLiteral TPureString in

  (* Translate the input symbolic values to pure expressions *)
  let input_exprs =
    List.map
      (fun (sv : V.symbolic_value) ->
        let fvar = SymbolicValueId.Map.find sv.sv_id ctx.sv_to_var in
        mk_texpr_from_fvar fvar)
      input_svs
  in

  (* The output type of the function *)
  let result_ty =
    let sg = translate_fun_sig_from_decomposed ctx.sg in
    sg.output
  in

  (* Build a call to one of the per-target functions *)
  let mk_target_call (fdr : T.fun_decl_ref) : texpr =
    let pure_generics =
      translate_fwd_generic_args (Some span) ctx.decls_ctx fdr.generics
    in
    let qualif : qualif =
      {
        id = FunOrOp (Fun (FromLlbc (FunId fdr.id, None)));
        generics = pure_generics;
      }
    in
    let call_ty =
      mk_arrows (List.map (fun (e : texpr) -> e.ty) input_exprs) result_ty
    in
    let func : texpr = { e = Qualif qualif; ty = call_ty } in
    [%add_loc] mk_apps span func input_exprs
  in

  (* Build the if-then-else chain (bottom-up) *)
  let tgt_fvar =
    mk_fresh_fvar ctx.fresh_fvar_id ~basename:(Some "tgt") str_ty
  in
  let tgt_expr = mk_texpr_from_fvar tgt_fvar in

  let mk_eq_scrut (target_name : string) : texpr =
    let str_lit : texpr =
      { e = Const (VPureString target_name); ty = str_ty }
    in
    let bool_ty = TLiteral TBool in
    let eq_qualif : qualif =
      { id = FunOrOp (Binop (Eq str_ty)); generics = empty_generic_args }
    in
    let eq_fn : texpr =
      { e = Qualif eq_qualif; ty = TArrow (str_ty, TArrow (str_ty, bool_ty)) }
    in
    let app1 : texpr =
      { e = App (eq_fn, tgt_expr); ty = TArrow (str_ty, bool_ty) }
    in
    { e = App (app1, str_lit); ty = bool_ty }
  in

  let rev_targets = List.rev targets in
  let _last_target_name, last_fdr = List.hd rev_targets in
  let remaining = List.rev (List.tl rev_targets) in

  let dispatch_expr =
    List.fold_right
      (fun (target_name, (fdr : T.fun_decl_ref)) else_branch ->
        let scrut = mk_eq_scrut target_name in
        let then_branch = mk_target_call fdr in
        [%add_loc] mk_switch span scrut (If (then_branch, else_branch)))
      remaining (mk_target_call last_fdr)
  in

  (* Wrap in a monadic let: [let tgt ← get_target; dispatch_expr] *)
  let get_target_call : texpr =
    let qualif : qualif =
      { id = FunOrOp (Fun (Pure GetTarget)); generics = empty_generic_args }
    in
    { e = Qualif qualif; ty = mk_result_ty str_ty }
  in
  let tgt_pat = mk_tpat_from_fvar None tgt_fvar in
  mk_closed_let span true tgt_pat get_target_call dispatch_expr

(** [opt_v]: the value to return, in case we translate a forward body.

    Remark: in case we merge the forward/backward functions, we introduce those
    in [translate_forward_end]. *)
and translate_return (ectx : C.eval_ctx) (opt_v : V.tvalue option)
    (ctx : bs_ctx) : texpr =
  [%ldebug "e: " ^ Print.option_to_string (tvalue_to_string ctx) opt_v];
  let opt_v = Option.map (tvalue_to_texpr ctx ectx) opt_v in
  (Option.get ctx.mk_return) ctx opt_v

and translate_function_call (call : S.call) (e : S.expr) (ctx : bs_ctx) : texpr
    =
  [%ltrace
    "- call.call_id:"
    ^ S.show_call_id call.call_id
    ^ "\n\n- call.generics:\n"
    ^ ctx_generic_args_to_string ctx call.generics
    ^ "\n\n- call.inst_sg:\n"
    ^ Print.option_to_string (inst_fun_sig_to_string call.ctx) call.inst_sg];
  (* We have to treat unsized casts separately *)
  match call.call_id with
  | S.Unop (Cast (CastUnsize (ty1, _, _))) ->
      let ty0 =
        match call.args with
        | [ arg ] -> arg.ty
        | _ -> [%internal_error] ctx.span
      in
      translate_cast_unsize call e ty0 ty1 ctx
  | _ -> translate_function_call_aux call e ctx

(** Check that the closure implementations passed as dictionaries to a function
    have the types the function expects. The result of a call to a closure
    depends on the regions of its signature (see
    {!SymbolicToPureTypes.lower_fn_trait_output}): the function may relate
    regions which the closure keeps apart, in which case the calls don't give
    back the borrowed values in the same way. We compare the types of the
    dictionaries as translated with the definitions of the function and of the
    implementations. *)
and check_fn_trait_dictionaries (ctx : bs_ctx) (span : Meta.span)
    (fid : A.FunDeclId.id) (generics : generic_args) : unit =
  let decls_ctx = ctx.decls_ctx in
  let is_fn_trait (id : trait_decl_id) =
    LlbcAstUtils.closure_trait_lang_item
      (T.TraitDeclId.Map.find id decls_ctx.crate.trait_decls)
    <> None
  in
  (* If the signature of the function couldn't be translated, translating the
     call fails anyway *)
  match A.FunOrMethodId.Map.find_opt (A.FunOrMethodId.Fun fid) ctx.fun_sigs with
  | None -> ()
  | Some { sg; _ } ->
      [%sanity_check] span
        (List.length sg.generics.trait_clauses = List.length generics.trait_refs);
      let subst = make_subst_from_generics sg.generics generics in
      List.iter2
        (fun (clause : trait_param) (tr : trait_ref) ->
          match tr.trait_id with
          | TraitImpl (impl_id, impl_generics) when is_fn_trait clause.trait_id ->
              let expected = generic_args_substitute subst clause.generics in
              let impl = T.TraitImplId.Map.find impl_id decls_ctx.crate.trait_impls in
              let impl_params, _ =
                translate_generic_params (Some span) decls_ctx impl.generics
              in
              let impl_trait =
                translate_trait_decl_ref (Some span) decls_ctx
                  (translate_fwd_ty (Some span) decls_ctx)
                  impl.impl_trait
              in
              let actual =
                generic_args_substitute
                  (make_subst_from_generics impl_params impl_generics)
                  impl_trait.decl_generics
              in
              [%cassert] span
                (expected.types = actual.types)
                ("Unimplemented: a closure is given back its arguments differently \
                  from what the function expects (the function relates regions of \
                  the arguments which the closure keeps apart).\nExpected: "
                ^ String.concat ", " (List.map (pure_ty_to_string ctx) expected.types)
                ^ "\nClosure: "
                ^ String.concat ", " (List.map (pure_ty_to_string ctx) actual.types))
          | _ -> ())
        sg.generics.trait_clauses generics.trait_refs

(** Handle the function call cases which are not unsized casts *)
and translate_function_call_aux (call : S.call) (e : S.expr) (ctx : bs_ctx) :
    texpr =
  (* Register the consumed mutable borrows to compute default values *)
  let ctx =
    List.fold_left (register_consumed_mut_borrows call.ctx) ctx call.args
  in
  (* Translate the function call *)
  let generics = ctx_translate_fwd_generic_args ctx call.generics in
  let args =
    let args = List.map (tvalue_to_texpr ctx call.ctx) call.args in
    let args_mplaces =
      List.map
        (translate_opt_mplace (Some call.span) ctx.decls_ctx)
        call.args_places
    in
    List.map
      (fun (arg, mp) -> mk_opt_mplace_texpr mp arg)
      (List.combine args args_mplaces)
  in
  let dest_mplace =
    translate_opt_mplace (Some call.span) ctx.decls_ctx call.dest_place
  in
  (* Retrieve the function id, and register the function call in the context
     if necessary. *)
  let ctx, fun_id, effect_info, args, back_funs, dest_v =
    match call.call_id with
    | S.Fun (fid, call_id) ->
        (* Regular function call *)
        (match fid with
        | Fun fid -> check_fn_trait_dictionaries ctx call.span fid generics
        | TraitMethod _ -> ());
        let fid_t = translate_fn_ptr_kind ctx fid in
        let func = Fun (FromLlbc (fid_t, None)) in
        (* Retrieve the effect information about this function (can fail,
         * takes a state as input, etc.) *)
        let effect_info = get_fun_effect_info ctx fid_t None in
        (* Generate the variables for the backward functions returned by the forward
           function. *)
        let ctx, ignore_fwd_output, back_funs, fn_mut_receiver =
          (* We need to compute the signatures of the backward functions. *)
          let sg = Option.get call.sg in
          let inst_sg = Option.get call.inst_sg in
          let decls_ctx = ctx.decls_ctx in
          let uninst_output =
            match fid with
            | Fun fid ->
                fun_decl_uninst_output decls_ctx
                  (A.FunDeclId.Map.find fid decls_ctx.fun_ctx.fun_decls)
            | TraitMethod _ -> sg.output
          in
          let dsg =
            translate_inst_fun_sig_to_decomposed_fun_type (Some ctx.span)
              decls_ctx fid_t inst_sg uninst_output
              (List.map (fun _ -> None) sg.inputs)
          in
          let back_tys = compute_back_tys_with_info dsg in
          [%ltrace
            "back_tys:\n "
            ^ String.concat "\n"
                (List.map (pure_ty_to_string ctx)
                   (List.map snd (List.filter_map (fun x -> x) back_tys)))];
          (* Introduce variables for the backward functions *)
          (* Compute a proper basename for the variables *)
          let back_fun_name =
            let name =
              match fid with
              | Fun fid ->
                  compute_back_fun_name ctx
                    (FunDeclId.Map.find fid ctx.fun_ctx.llbc_fun_decls)
              | TraitMethod (trait_ref, method_id) ->
                  Charon.GAstUtils.get_method_name ctx.decls_ctx.crate
                    trait_ref.trait_decl_ref.id method_id
            in
            name ^ "_back"
          in
          let ctx, back_vars =
            fresh_opt_vars
              (List.map
                 (fun ty ->
                   match ty with
                   | None -> None
                   | Some (_back_sg, ty) ->
                       (* We insert a name for the variable only if the type
                          is an arrow type. If it is not, it means the backward
                          function is degenerate (it takes no inputs) so it is
                          not a function anymore but a value: it doesn't make
                          sense to use a name like "back...". *)
                       let name =
                         if is_arrow_ty ty then Some back_fun_name else None
                       in
                       Some (name, ty))
                 back_tys)
              ctx
          in
          let back_funs =
            List.filter_map (Option.map (mk_tpat_from_fvar None)) back_vars
          in

          (* Update the information about the backward functions *)
          let ctx =
            let backs, ignored =
              List.partition
                (fun (_, v) -> Option.is_some v)
                (List.combine call.abstractions back_vars)
            in
            let ignored = List.map fst ignored in
            let backs =
              List.map
                (fun (aid, fv) ->
                  let fvar = mk_texpr_from_fvar (Option.get fv) in
                  (aid, { fvar; can_fail = false }))
                backs
            in
            let ctx =
              {
                ctx with
                abs_id_to_info = V.AbsId.Map.add_list backs ctx.abs_id_to_info;
                ignored_abs_ids =
                  V.AbsId.Set.add_list ignored ctx.ignored_abs_ids;
              }
            in
            ctx
          in

          (* The calls through [FnMut::call_mut] give the closure state
             separately (see {!fn_mut_receiver_position}) *)
          let fn_mut_receiver =
            match fid with
            | TraitMethod (trait_ref, _)
              when LlbcAstUtils.closure_trait_lang_item
                     (T.TraitDeclId.Map.find trait_ref.trait_decl_ref.id
                        decls_ctx.crate.trait_decls)
                   = Some RustcLangItemFnMut ->
                Some (fn_mut_receiver_position (Some ctx.span) inst_sg dsg)
            | _ -> None
          in
          (ctx, dsg.fwd_info.ignore_output, back_funs, fn_mut_receiver)
        in
        (* Compute the pattern for the destination *)
        let ctx, dest = fresh_var_for_symbolic_value call.dest ctx in
        let dest = mk_tpat_from_fvar dest_mplace dest in
        let dest =
          (* Here there is something subtle: as we might ignore the output
             of the forward function (because it translates to unit) we do NOT
             necessarily introduce in the let-binding the variable to which we
             map the symbolic value which was introduced for the output of the
             function call. This would be problematic if later we need to
             translate this symbolic value, but we implemented
             {!symbolic_value_to_texpr} so that it doesn't perform any
             lookups if the symbolic value has type unit.
          *)
          let vars =
            if ignore_fwd_output then back_funs else dest :: back_funs
          in
          match fn_mut_receiver with
          | None -> mk_simpl_tuple_pat vars
          | Some receiver ->
              mk_simpl_tuple_pat
                [
                  mk_simpl_tuple_pat (List.filteri (fun i _ -> i <> receiver) vars);
                  List.nth vars receiver;
                ]
        in
        (* Register the forward call (some information, for instance about
           the places where the values come from, will be useful later to
           compute names for the values given back by the backward functions) *)
        let ctx =
          { ctx with calls = V.FunCallId.Map.add call_id call ctx.calls }
        in
        (ctx, func, effect_info, args, back_funs, dest)
    | S.Unop E.Not -> (
        match args with
        | [ arg ] ->
            let ty =
              let lit_ty = ty_as_literal ctx.span arg.ty in
              match lit_ty with
              | TBool -> None
              | TInt int_ty -> Some (V.Signed int_ty)
              | TUInt int_ty -> Some (V.Unsigned int_ty)
              | _ -> [%craise] ctx.span "Unreachable"
            in
            let effect_info =
              { can_fail = false; can_diverge = false; is_rec = false }
            in
            let ctx, dest = fresh_var_for_symbolic_value call.dest ctx in
            let dest = mk_tpat_from_fvar dest_mplace dest in
            (ctx, Unop (Not ty), effect_info, args, [], dest)
        | _ -> [%craise] ctx.span "Unreachable")
    | S.Unop (E.Neg overflow) -> (
        match args with
        | [ arg ] ->
            let int_ty = ty_as_integer ctx.span arg.ty in
            (* Note that negation can lead to an overflow and thus fail (it
             * is thus monadic) *)
            let effect_info =
              {
                can_fail = overflow <> OWrap;
                can_diverge = false;
                is_rec = false;
              }
            in
            let ctx, dest = fresh_var_for_symbolic_value call.dest ctx in
            let dest = mk_tpat_from_fvar dest_mplace dest in
            (ctx, Unop (Neg (overflow, int_ty)), effect_info, args, [], dest)
        | _ -> [%craise] ctx.span "Unreachable")
    | S.Unop (E.Cast kind) -> begin
        let arg_ty =
          match call.args with
          | [ arg ] -> arg.ty
          | _ -> [%internal_error] ctx.span
        in
        let kind, can_fail =
          match kind with
          | CastScalar tgt_ty ->
              let src_ty =
                match arg_ty with
                | TScalar src_ty -> src_ty
                | _ -> [%internal_error] ctx.span
              in
              let src_ty = translate_literal_type src_ty in
              let tgt_ty = translate_literal_type tgt_ty in
              (CastLit (src_ty, tgt_ty), not (Config.backend () = Lean))
          | CastRawPtr tgt_ty ->
              (* We only support casts between pointers to literal types for now *)
              let get_ty (ty : T.ty) =
                match ty with
                | TRawPtr (TScalar scalar_ty, rkind) ->
                    let mut =
                      match rkind with
                      | RMut -> Mut
                      | RShared -> Const
                    in
                    (scalar_ty, mut)
                | _ ->
                    let env = bs_ctx_to_fmt_env ctx in
                    [%craise] ctx.span
                      ("Raw ptr casts are only supported between pointers to \
                        literal types; found: "
                      ^ Charon.Print.cast_kind_to_string env kind)
              in
              let src_ty, src_mut = get_ty arg_ty in
              let tgt_ty, tgt_mut = get_ty tgt_ty in
              let src_ty = translate_literal_type src_ty in
              let tgt_ty = translate_literal_type tgt_ty in
              (CastRawPtr ((src_ty, src_mut), (tgt_ty, tgt_mut)), true)
          | CastPtrExposeProvenance _ ->
              [%craise] ctx.span "Unsupported: pointer to address casts"
          | CastPtrWithExposedProvenance _ ->
              [%craise] ctx.span "Unsupported: address to pointer casts"
          | CastFnDefToFnPtr | CastFnPtrToUnsafe ->
              [%craise] ctx.span "TODO: function casts"
          | CastSubtype _ -> [%craise] ctx.span "Unsupported: subtype casts"
          | CastUnsize _ ->
              (* We shouldn't get there: this case should have been detected before
               and handled in [translate_cast_unsize] *)
              [%internal_error] ctx.span
          | CastTransmute _ -> [%craise] ctx.span "Unsupported: transmute"
          | CastConcretize _ ->
              [%craise] ctx.span "Unsupported: `dyn Trait` concretization"
        in
        (* Note that casts can fail *)
        let effect_info = { can_fail; can_diverge = false; is_rec = false } in
        let ctx, dest = fresh_var_for_symbolic_value call.dest ctx in
        let dest = mk_tpat_from_fvar dest_mplace dest in
        (ctx, Unop (Cast kind), effect_info, args, [], dest)
      end
    | S.Binop binop -> (
        [%ldebug
          "- binop: " ^ binop_to_string binop ^ "\n- args:\n"
          ^ Print.list_to_string ~sep:"\n"
              (fun (e : texpr) ->
                texpr_to_string ctx e ^ " : " ^ pure_ty_to_string ctx e.ty)
              args];
        match args with
        | [ arg0; arg1 ] ->
            let effect_info =
              {
                can_fail = ExpressionsUtils.binop_can_fail binop;
                can_diverge = false;
                is_rec = false;
              }
            in
            let ctx, dest = fresh_var_for_symbolic_value call.dest ctx in
            let dest = mk_tpat_from_fvar dest_mplace dest in
            let get_single_int_ty () =
              let int_ty0 = ty_as_integer ctx.span arg0.ty in
              let int_ty1 = ty_as_integer ctx.span arg1.ty in
              [%sanity_check] ctx.span (int_ty0 = int_ty1);
              int_ty0
            in
            (* The comparison operations accept both integers and booleans *)
            let get_single_lit_ty () =
              let lit_ty0 = ty_as_literal ctx.span arg0.ty in
              let lit_ty1 = ty_as_literal ctx.span arg1.ty in
              [%sanity_check] ctx.span (lit_ty0 = lit_ty1);
              lit_ty0
            in
            let binop =
              match binop with
              | Expressions.BitXor ->
                  if arg0.ty = TLiteral TBool then BoolXor
                  else BitXor (get_single_int_ty ())
              | Expressions.BitAnd ->
                  if arg0.ty = TLiteral TBool then BoolAnd
                  else BitAnd (get_single_int_ty ())
              | Expressions.BitOr ->
                  if arg0.ty = TLiteral TBool then BoolOr
                  else BitOr (get_single_int_ty ())
              | Expressions.Eq ->
                  [%sanity_check] ctx.span (arg0.ty = arg1.ty);
                  Eq arg0.ty
              | Expressions.Ne ->
                  [%sanity_check] ctx.span (arg0.ty = arg1.ty);
                  Ne arg0.ty
              | Expressions.Lt -> Lt (get_single_lit_ty ())
              | Expressions.Le -> Le (get_single_lit_ty ())
              | Expressions.Ge -> Ge (get_single_lit_ty ())
              | Expressions.Gt -> Gt (get_single_lit_ty ())
              | Expressions.Add om -> Add (om, get_single_int_ty ())
              | Expressions.Sub om -> Sub (om, get_single_int_ty ())
              | Expressions.Mul om -> Mul (om, get_single_int_ty ())
              | Expressions.Div om -> Div (om, get_single_int_ty ())
              | Expressions.Rem om -> Rem (om, get_single_int_ty ())
              | Expressions.Shl om ->
                  let ty0 = ty_as_integer ctx.span arg0.ty in
                  let ty1 = ty_as_integer ctx.span arg1.ty in
                  Shl (om, ty0, ty1)
              | Expressions.Shr om ->
                  let ty0 = ty_as_integer ctx.span arg0.ty in
                  let ty1 = ty_as_integer ctx.span arg1.ty in
                  Shr (om, ty0, ty1)
              | Expressions.Cmp -> Cmp (get_single_int_ty ())
            in
            (ctx, Binop binop, effect_info, args, [], dest)
        | _ -> [%craise] ctx.span "Unreachable")
  in
  let func = { id = FunOrOp fun_id; generics } in
  let input_tys = (List.map (fun (x : texpr) -> x.ty)) args in
  let ret_ty =
    if effect_info.can_fail then mk_result_ty dest_v.ty else dest_v.ty
  in
  let func_ty = mk_arrows input_tys ret_ty in
  let func = { e = Qualif func; ty = func_ty } in
  let call_e = [%add_loc] mk_apps ctx.span func args in
  (* This is a **hack** for [Box::new]: introduce backward functions
     which are the identity if we instantiated [Box::new] with types
     containing mutable borrows.

     We simply replace the function call with a tuple: (call to [Box::new], backward functions).

     TODO: remove once we have partial monomorphisation.
  *)
  let ctx, call_e =
    match call.call_id with
    | S.Fun (Fun fid, _)
      when (FunDeclId.Map.find fid ctx.fun_ctx.llbc_fun_decls).item_meta
             .diagnostic_item = Some "box_new" ->
        let ctx, back_funs_bodies =
          List.fold_left_map
            (fun ctx (f : tpat) ->
              let ty, _ = dest_arrow_ty ctx.span f.ty in
              let ctx, v = fresh_var (Some "back") ty ctx in
              let pat = mk_tpat_from_fvar None v in
              (ctx, mk_closed_lambda ctx.span pat (mk_texpr_from_fvar v)))
            ctx back_funs
        in
        (* We also need to change the type of the function *)
        let call_e =
          let call, args = destruct_apps call_e in
          match args with
          | [ x ] ->
              let call = { call with ty = mk_arrows [ x.ty ] x.ty } in
              [%add_loc] mk_app ctx.span call x
          | _ -> [%internal_error] ctx.span
        in
        let call_e =
          mk_simpl_tuple_texpr ctx.span (call_e :: back_funs_bodies)
        in
        (ctx, call_e)
    | _ -> (ctx, call_e)
  in
  (* This is a **hack** for [core::result::{core::result::Result<@T, @E>}::unwrap]:
     introduce a call to a special [Result.unwrap.mut] if we call the function with mutable
     borrows.

     TODO: remove once we have partial monomorphisation.
  *)
  let call_e =
    match call.call_id with
    | S.Fun (Fun fid, _)
      when List.exists
             (TypesUtils.ty_has_mut_borrows ctx.type_ctx.type_infos)
             call.generics.types -> (
        match FunDeclId.Map.find_opt fid ctx.decls_ctx.fun_ctx.fun_decls with
        | None -> call_e
        | Some fun_decl ->
            (* Check if the function is [core::result::{core::result::Result<@T, @E>}::unwrap] *)
            let unwrap_pat =
              NameMatcher.parse_pattern
                "core::result::{core::result::Result<@T, @E>}::unwrap"
            in
            if
              ExtractName.match_name ctx.decls_ctx.crate unwrap_pat
                fun_decl.item_meta.name
            then
              (* Update the call *)
              let app, args = destruct_apps call_e in
              match app.e with
              | Qualif { id = _; generics } ->
                  [%add_loc] mk_apps ctx.span
                    {
                      e =
                        Qualif
                          {
                            id = FunOrOp (Fun (Pure ResultUnwrapMut));
                            generics;
                          };
                      ty = app.ty;
                    }
                    args
              | _ -> [%internal_error] ctx.span
            else call_e)
    | _ -> call_e
  in
  [%ldebug "call_e: " ^ texpr_to_string ctx call_e];
  [%ldebug
    "- dest_v.ty: "
    ^ pure_ty_to_string ctx dest_v.ty
    ^ "\n- call_e.ty: "
    ^ pure_ty_to_string ctx call_e.ty];
  [%sanity_check] ctx.span
    (let call_ty =
       if effect_info.can_fail then unwrap_result_ty ctx.span call_e.ty
       else call_e.ty
     in
     dest_v.ty = call_ty);
  (* Translate the next expression *)
  let next_e = translate_expr e ctx in
  (* Put together *)
  [%add_loc] mk_closed_checked_let ctx effect_info.can_fail dest_v call_e next_e

and translate_cast_unsize (call : S.call) (e : S.expr) (ty0 : T.ty) (ty1 : T.ty)
    (ctx : bs_ctx) : texpr =
  (* Retrieve the information about the cast *)
  let info =
    InterpExpressions.cast_unsize_to_modified_fields ctx.span call.ctx ty0 ty1
  in

  (* Process the arguments and the destination *)
  let dest_mplace =
    translate_opt_mplace (Some call.span) ctx.decls_ctx call.dest_place
  in
  let ctx, dest = fresh_var_for_symbolic_value call.dest ctx in
  let dest = mk_tpat_from_fvar dest_mplace dest in
  let arg =
    match call.args with
    | [ arg ] -> arg
    | _ -> [%internal_error] ctx.span
  in
  let arg = tvalue_to_texpr ctx call.ctx arg in
  let arg_mp =
    translate_opt_mplace (Some call.span) ctx.decls_ctx
      (List.hd call.args_places)
  in
  let arg = mk_opt_mplace_texpr arg_mp arg in

  (* Small helper to create an [array_to_slice] expression *)
  let mk_array_to_slice (v : texpr) : texpr =
    let ty, n = ty_as_array ctx.span v.ty in
    let generics =
      { types = [ ty ]; const_generics = [ n ]; trait_refs = [] }
    in
    let func = { id = FunOrOp (Unop ArrayToSlice); generics } in
    let input_ty = v.ty in
    let ret_ty = TAdt (TBuiltin TSlice, mk_generic_args_from_types [ ty ]) in
    let func_ty = mk_arrows [ input_ty ] ret_ty in
    let func = { e = Qualif func; ty = func_ty } in
    [%add_loc] mk_apps ctx.span func [ v ]
  in

  (* Create the cast expression *)
  let cast_expr =
    match info with
    | None ->
        (* This is a cast from a boxed array to a boxed slice: we simply insert
           a call to [array_to_slice] *)
        mk_array_to_slice arg
    | Some (adt_id, generics, field_id, ty0, _) ->
        (* This is cast between structures.
           We update the last field of the structure by using [array_to_slice] *)
        let adt_id = TAdtId adt_id in
        let generics = ctx_translate_fwd_generic_args ctx generics in
        let adt_ty = TAdt (adt_id, generics) in

        (* Create the field access expression *)
        let ty0 = ctx_translate_fwd_ty ctx ty0 in
        let field =
          let qualif : qualif = { id = Proj { adt_id; field_id }; generics } in
          let qualif_ty = mk_arrows [ adt_ty ] ty0 in
          let qualif = { e = Qualif qualif; ty = qualif_ty } in
          [%add_loc] mk_app ctx.span qualif arg
        in

        (* Create the array to slice expression *)
        let nfield = mk_array_to_slice field in

        (* Create the field update expression *)
        let updt =
          let updt =
            StructUpdate
              {
                struct_id = adt_id;
                init = Some arg;
                updates = [ (field_id, nfield) ];
              }
          in
          let ty = arg.ty in
          { e = updt; ty }
        in
        updt
  in

  (* Create the let-binding *)
  let next_e = translate_expr e ctx in
  let monadic = false in
  [%add_loc] mk_closed_checked_let ctx monadic dest cast_expr next_e

and translate_end_abs (ectx : C.eval_ctx) (abs : V.abs)
    (abs_level : V.abs_level) (e : S.expr) (ctx : bs_ctx) : texpr =
  [%ltrace "abstraction kind: " ^ V.show_abs_kind abs.kind];
  match abs.kind with
  | V.SynthInput rg_id ->
      translate_end_abstraction_synth_input ectx abs e ctx rg_id abs_level
  | (V.FunCall _ | V.Loop _ | V.Join | V.WithCont)
    when (not (V.SymbolicValueId.Set.is_empty ctx.other_groups_svs))
         && not
              (V.SymbolicValueId.Set.disjoint (fst (abs_meta_svs abs))
                 ctx.other_groups_svs) ->
      (* The backward computation of the abstraction consumes values of the
         path of another region group: its results belong to that path *)
      let other_groups_svs =
        V.SymbolicValueId.Set.union (snd (abs_meta_svs abs))
          ctx.other_groups_svs
      in
      translate_expr e { ctx with other_groups_svs }
  | V.FunCall (call_id, _) ->
      translate_end_abstraction_fun_call ectx abs abs_level e call_id ctx
  | V.SynthRet rg_id ->
      translate_end_abstraction_synth_ret ectx abs e ctx rg_id abs_level
  | V.Loop _ | V.Join ->
      translate_end_abstraction_join_or_loop ectx abs abs_level e ctx
  | V.WithCont -> translate_end_abstraction_with_cont ectx abs abs_level e ctx
  | V.Identity | V.CopySymbolicValue | V.Static ->
      translate_end_abs_identity ectx abs abs_level e ctx

(** The symbolic values an ended abstraction consumed and the symbolic values
    it gave back, as recorded in its meta-values *)
and abs_meta_svs (abs : V.abs) :
    V.SymbolicValueId.Set.t * V.SymbolicValueId.Set.t =
  let consumed = ref V.SymbolicValueId.Set.empty in
  let given_back = ref V.SymbolicValueId.Set.empty in
  let add set id = set := V.SymbolicValueId.Set.add id !set in
  let value_visitor =
    object
      inherit [_] V.iter_tvalue
      method! visit_symbolic_value_id _ id = add consumed id
    end
  in
  let visitor =
    object
      inherit [_] V.iter_abs
      method! visit_mvalue _ v = value_visitor#visit_tvalue () v
      method! visit_msymbolic_value_id _ id = add consumed id
      method! visit_mconsumed_symb _ s = add consumed s.sv_id

      method! visit_aended_mut_borrow_meta _ m =
        add given_back m.given_back.sv_id

      method! visit_ended_proj_borrow_meta _ m =
        add given_back m.given_back.sv_id
    end
  in
  visitor#visit_abs () abs;
  (!consumed, !given_back)

(** The number of projectors of borrows of an abstraction which handed off their
    value at [level] (see the field [handoff] of {!Values.ended_proj_borrow_meta}) *)
and abs_count_handoffs (abs : V.abs) (level : V.abs_level) : int =
  let count = ref 0 in
  let visitor =
    object
      inherit [_] V.iter_abs

      method! visit_AEndedProjBorrows () { mvalues; _ } =
        if mvalues.handoff = Some level then incr count
    end
  in
  visitor#visit_abs () abs;
  !count

and translate_end_abstraction_synth_input (ectx : C.eval_ctx) (abs : V.abs)
    (e : S.expr) (ctx : bs_ctx) (rg_id : T.RegionGroupId.id)
    (abs_level : V.abs_level) : texpr =
  [%ltrace
    "- function: "
    ^ name_to_string ctx ctx.fun_decl.item_meta.name
    ^ "\n- rg_id: "
    ^ T.RegionGroupId.to_string rg_id
    ^ "\n- eval_ctx:\n"
    ^ eval_ctx_to_string ~span:(Some ctx.span) ectx
    ^ "\n- abs:\n" ^ abs_to_string ctx abs ^ "\n- abs_level: "
    ^ string_of_int abs_level];

  (* When we end an input abstraction, this input abstraction gets back
     the borrows which it introduced in the context through the input
     values: by listing those values, we get the values which are given
     back by one of the backward functions we are synthesizing.

     Note that in the case of nested borrows we might have to end synthesis
     input abstractions when synthesizing a different backward function. *)
  let bid = Option.get ctx.bid in

  if rg_id = bid && abs_level = 0 then (
    (* First, introduce the given back variables.

       For every consumed value we introduce a fresh variables and a let-binding:
       {[
         let x0 = v0 in
         let x1 = v1 in
         ...
       ]}
       We also update the context to store these fresh variables.
       Upon reaching the [return], we simply output a tuple grouping those
       variables:
       {[
         (x0, x1, ...)
       ]}
    *)
    let ctx, given_back_variables =
      let back_sg = RegionGroupId.Map.find rg_id ctx.sg.fun_ty.back_sg in
      match
        List.find_opt (fun (level, _) -> level = abs_level) back_sg.outputs
      with
      | None ->
          (* Can happen if the abstraction has no output - but should be for level 0 *)
          [%sanity_check] ctx.span (abs_level = 0);
          ( {
              ctx with
              backward_outputs = AbsLevelMap.add 0 [] ctx.backward_outputs;
            },
            [] )
      | Some (_, outputs) ->
          let ctx, vars = fresh_vars outputs ctx in
          [%sanity_check] ctx.span
            (not (AbsLevelMap.mem abs_level ctx.backward_outputs));
          let backward_outputs =
            AbsLevelMap.add abs_level vars ctx.backward_outputs
          in
          ({ ctx with backward_outputs }, vars)
    in

    (* Get the list of values consumed by the abstraction upon ending *)
    let consumed_values = abs_to_consumed ctx ectx abs abs_level in

    [%ltrace
      "\n- given back variables types:\n"
      ^ Print.list_to_string
          (fun (v : fvar) -> pure_ty_to_string ctx v.ty)
          given_back_variables
      ^ "\n\n- consumed values:\n"
      ^ Print.list_to_string
          (fun e -> texpr_to_string ctx e ^ " : " ^ pure_ty_to_string ctx e.ty)
          consumed_values];
    (* TODO: generalize this. The backward functions of the short-lived regions
       will introduce the backward functions of the long-lived regions. *)
    [%sanity_check] ctx.span
      ((given_back_variables = [] && consumed_values = []) || rg_id = bid);

    (* Prepare the let-bindings *)
    let given_back_variables =
      List.map (mk_tpat_from_fvar None) given_back_variables
    in
    [%sanity_check] ctx.span
      (List.length given_back_variables = List.length consumed_values);
    let variables_values = List.combine given_back_variables consumed_values in

    (* Sanity check: the two lists match (same types) *)
    (* TODO: normalize the types *)
    if !Config.type_check_pure_code then
      List.iter
        (fun (var, v) ->
          [%sanity_check] ctx.span ((var : tpat).ty = (v : texpr).ty))
        variables_values;
    (* Translate the next expression *)
    let next_e = translate_expr e ctx in
    (* Generate the assignemnts *)
    let monadic = false in
    mk_closed_checked_lets __FILE__ __LINE__ ctx monadic variables_values next_e)
  else if rg_id = bid && abs_level > 0 then (
    [%ldebug "abs_level > 0 (" ^ string_of_int abs_level ^ ")"];

    (* The abstraction actually introduces values bound by a lambda, rather than
       consuming values *)

    (* Introduce fresh variables for the values output by the abstraction *)
    let ctx, input_values = abs_to_given_back None abs abs_level ctx in

    (* Lookup the values which are bound in the lambda defining the backward function *)
    let bound_values =
      [%unwrap_with_span] ctx.span
        (RegionGroupId.Map.find_opt rg_id ctx.backward_inputs)
        "Internal error: please file an issue"
    in
    let bound_values =
      match AbsLevelMap.find_opt abs_level bound_values with
      | None -> []
      | Some values -> values
    in

    [%ldebug
      "- input_values:\n"
      ^ Print.list_to_string (tpat_to_string ctx) input_values
      ^ "\n- bound_values:\n"
      ^ Print.list_to_string (fvar_to_string ctx) bound_values];

    (* Introduce the let bindings to link the fresh values we introduced above to the
       ones bound in the lambda. *)
    [%sanity_check] ctx.span
      (List.length input_values = List.length bound_values);
    let eqs =
      List.combine input_values (List.map mk_texpr_from_fvar bound_values)
    in
    (* Translate the next expression *)
    let next_e =
      let back_sg = RegionGroupId.Map.find rg_id ctx.sg.fun_ty.back_sg in
      if List.mem_assoc abs_level back_sg.outputs then (
        (* A stage of a staged backward function (see
           {!SymbolicToPureTypes.mk_back_ty}): it gives back the values it
           received, which the abstraction handed off to the loans of the
           replaced inner borrows (see the field [handoff] of
           {!Values.ended_proj_borrow_meta}), and the next stage *)
        [%cassert] ctx.span
          (abs_count_handoffs abs abs_level = List.length input_values)
          "Unimplemented: a stage of a backward function gives back values \
           which were not handed off";
        let next_inputs =
          List.concat_map snd
            (List.filter
               (fun (level, _) -> level < abs_level)
               (List.rev (AbsLevelMap.to_list (RegionGroupId.Map.find rg_id ctx.backward_inputs))))
        in
        let next_stage =
          mk_closed_lambdas_from_fvars ctx.span next_inputs
            (List.map (fun _ -> None) next_inputs)
            (translate_expr e ctx)
        in
        mk_simpl_tuple_texpr ctx.span
          [
            mk_simpl_tuple_texpr ctx.span
              (List.map mk_texpr_from_fvar bound_values);
            next_stage;
          ])
      else translate_expr e ctx
    in
    (* Generate the assignemnts *)
    let monadic = false in
    mk_closed_checked_lets __FILE__ __LINE__ ctx monadic eqs next_e)
  else
    (* An input abstraction of another region group: with nested borrows, the
       values given back to it (when a sub-abstraction ends) are inputs of the
       backward function of its region group, not of the one we synthesize.
       They are not available here: if the backward function we synthesize
       used them, translating it would fail to find them. *)
    translate_expr e ctx

and translate_end_abstraction_fun_call (ectx : C.eval_ctx) (abs : V.abs)
    (abs_level : abs_level) (e : S.expr) (call_id : V.fun_call_id)
    (ctx : bs_ctx) : texpr =
  [%ltrace
    "abs (level: " ^ string_of_int abs_level ^ "):\n" ^ abs_to_string ctx abs];
  let call =
    [%unwrap_with_span] ctx.span
      (V.FunCallId.Map.find_opt call_id ctx.calls)
      "Internal error: please file an issue"
  in
  let info = V.AbsId.Map.find_opt abs.abs_id ctx.abs_id_to_info in
  (* For now we do not support sub-abstractions giving back values.

     This means we ignore ending fun call sub-abstractions for level > 0, and
     the sub-abstraction at level 0 consumes everything.

     TODO: generalize. We should keep track of the sub-abstractions of higher-level:
     every time we end a sub-abstraction we add more inputs to the same backward function.
     We would get something like this:
     {[
       let (y, back0) = f x in (* function call *)
       ...
       let back1 = back0 z in (* ending sub-abs at level 1 *)
       let x' = back1 z' in   (* ending sub-abs at level 0 *)
       ...
     ]}
   *)
  if abs_level > 0 then (
    (* Check that there are no outputs *)
    let ctx, outputs = abs_to_given_back None abs abs_level ctx in
    [%cassert] ctx.span (outputs = []) "Unimplemented";
    (* Continue *)
    translate_expr e ctx)
  else
    (* Retrieve the values consumed upon ending the loans inside this
     abstraction: those give us the input values *)
    let back_inputs =
      (* For now we do not support sub-abstractions giving back values.
         This means that the sub-abstraction at level 0 will consume all the
         inputs for the stricter levels.
         TODO: generalize.
       *)
      [%sanity_check] ctx.span (abs_level = 0);
      (* Consume all the values, level by level *)
      let max_level = InterpBorrowsCore.get_max_sub_abs ~with_ended:true abs in
      [%ldebug "max_level: " ^ string_of_int max_level];
      (* Note that we always push the outputs at the beginning of the stack,
         which means the outputs of the highest sub-abstractions will end up
         being first *)
      let inputs = ref [] in
      for level = 0 to max_level do
        match abs_to_consumed ctx ectx abs level with
        | [] -> [%ldebug "no inputs at level " ^ string_of_int level]
        | inputs' ->
            [%ldebug
              "inputs at level " ^ string_of_int level ^ ":\n"
              ^ Print.list_to_string (texpr_to_string ctx) inputs'];
            inputs := mk_simpl_tuple_texpr ctx.span inputs' :: !inputs
      done;
      [%ldebug "inputs:\n" ^ Print.list_to_string (texpr_to_string ctx) !inputs];
      !inputs
    in
    (* Retrieve the values given back by this function: those are the output
       values. We rely on the fact that there are no nested borrows to use the
       meta-place information from the input values given to the forward function
       (we need to add [None] for the return avalue).

       Note: [simplify_dummy_vales_useless_abs] modifies the structure of the
       abstractions with the consequence that the avalues don't match the
       places - we check that the length is the same for this reason.
       TODO: fix the issue. The problem comes from the fact that [simplify_dummy_vales_useless_abs]
       sometimes filters avalues. We should store the place the value comes from
       as meta-information. *)
    let output_mpl =
      let mpl =
        List.append
          (List.map
             (translate_opt_mplace (Some call.span) ctx.decls_ctx)
             call.args_places)
          [ None ]
      in
      if List.length mpl = List.length abs.avalues then Some mpl else None
    in
    let ctx, outputs = abs_to_given_back output_mpl abs abs_level ctx in
    (* Group the output values together *)
    let output = mk_simpl_tuple_pat outputs in
    (* Translate the next expression *)
    let next_e ctx = translate_expr e ctx in
    (* Put everything together *)
    let args = List.map (mk_opt_mplace_texpr None) back_inputs in
    (* The backward function might have been filtered if it does nothing
     (consumes unit and returns unit). *)
    match info with
    | None -> next_e ctx
    | Some info ->
        [%ltrace
          let args = List.map (texpr_to_string ctx) args in
          "func: "
          ^ texpr_to_string ctx info.fvar
          ^ "\nfunc type: "
          ^ pure_ty_to_string ctx info.fvar.ty
          ^ "\n\nargs:\n" ^ String.concat "\n" args];
        let call = [%add_loc] mk_apps ctx.span info.fvar args in
        (* Introduce a match if necessary *)
        let ctx, (output, call) = decompose_let_match ctx output call in
        (* Translate the next expression and construct the let *)
        [%add_loc] mk_closed_checked_let ctx info.can_fail output call
          (next_e ctx)

and translate_end_abs_identity (ectx : C.eval_ctx) (abs : V.abs)
    (abs_level : abs_level) (e : S.expr) (ctx : bs_ctx) : texpr =
  [%cassert] ctx.span (abs_level = 0) "Unimplemented";

  (* We simply check that the abstraction only contains shared borrows/loans,
     and translate the next expression *)

  (* We can do this simply by checking that it consumes and gives back nothing *)
  let inputs = abs_to_consumed ctx ectx abs abs_level in
  let ctx, outputs = abs_to_given_back None abs abs_level ctx in
  [%sanity_check] ctx.span (inputs = []);
  [%sanity_check] ctx.span (outputs = []);

  (* Translate the next expression *)
  translate_expr e ctx

and translate_end_abstraction_synth_ret (ectx : C.eval_ctx) (abs : V.abs)
    (e : S.expr) (ctx : bs_ctx) (rg_id : T.RegionGroupId.id)
    (abs_level : abs_level) : texpr =
  [%ltrace "Translating ended synthesis abstraction: " ^ abs_to_string ctx abs];
  [%cassert] ctx.span (abs_level = 0) "Unimplemented";
  (* If we end the abstraction which consumed the return value of the function
     we are synthesizing, we get back the borrows which were inside. Those borrows
     are actually input arguments of the backward function we are synthesizing.
     So we simply need to introduce proper let bindings.

     For instance:
     {[
       fn id<'a>(x : &'a mut u32) -> &'a mut u32 {
         x
       }
     ]}

     Upon ending the return abstraction for 'a, we get back the borrow for [x].
     This new value is the second argument of the backward function:
     {[
       let id_back x nx = nx
     ]}

     In practice, upon ending this abstraction we introduce a useless
     let-binding:
     {[
       let id_back x nx =
       let s = nx in // the name [s] is not important (only collision matters)
       ...
     ]}

     This let-binding later gets inlined during a micro-pass.
  *)
  (* First, retrieve the list of variables used for the inputs for the
     backward function.

     TODO: the inputs might be missing if we are translating an ancestor region.
     For now we check that the inputs should be empty so that it works for nested
     shared borrows (but the inputs won't be empty for nested mutable borrows) *)
  [%sanity_check] ctx.span (Option.is_some ctx.bid);
  let bid = Option.get ctx.bid in
  (* Two cases depending on whether the region we're ending is an ancestor region
     or not *)

  if rg_id = bid then (
    let inputs =
      match T.RegionGroupId.Map.find_opt rg_id ctx.backward_inputs with
      | None -> [%internal_error] ctx.span
      | Some inputs -> (
          (* There may be no inputs if the abstraction consumes nothing, but it should
           be only for level 0 *)
          match AbsLevelMap.find_opt abs_level inputs with
          | Some inputs -> inputs
          | None ->
              [%sanity_check] ctx.span (abs_level = 0);
              [])
    in
    [%ltrace
      "Consumed inputs: " ^ Print.list_to_string (fvar_to_string ctx) inputs];
    (* Retrieve the values consumed upon ending the loans inside this
     * abstraction: as there are no nested borrows, there should be none. *)
    let consumed = abs_to_consumed ctx ectx abs abs_level in
    [%cassert] ctx.span (consumed = []) "Nested borrows are not supported yet";
    (* Retrieve the values given back upon ending this abstraction - note that
     we don't provide meta-place information, because those assignments will
     be inlined anyway... *)
    [%ltrace "abs: " ^ abs_to_string ctx abs];
    let ctx, given_back = abs_to_given_back_no_mp abs abs_level ctx in
    [%ltrace
      "given back: " ^ Print.list_to_string (tpat_to_string ctx) given_back];
    [%sanity_check] ctx.span (List.length given_back = List.length inputs);
    (* Link the inputs to those given back values - note that this also
     checks we have the same number of values, of course *)
    let given_back_inputs = List.combine given_back inputs in
    (* Sanity check *)
    List.iter
      (fun ((given_back, input) : tpat * fvar) ->
        [%ltrace
          "- given_back ty: "
          ^ pure_ty_to_string ctx given_back.ty
          ^ "\n- sig input ty: "
          ^ pure_ty_to_string ctx input.ty];
        [%sanity_check] ctx.span (given_back.ty = input.ty))
      given_back_inputs;
    (* Prepare the let-bindings by introducing a match if necessary *)
    let given_back_inputs =
      List.map (fun (v, e) -> (v, mk_texpr_from_fvar e)) given_back_inputs
    in
    let ctx, given_back_inputs =
      List.fold_left_map
        (fun ctx (v, e) -> decompose_let_match ctx v e)
        ctx given_back_inputs
    in
    (* Translate the next expression *)
    let next_e = translate_expr e ctx in
    (* Generate the assignments *)
    let monadic = false in
    mk_closed_checked_lets __FILE__ __LINE__ ctx monadic given_back_inputs
      next_e)
  else
    (* The values given back to the return abstraction of another region group
       are inputs of the backward function of this group *)
    let other_groups_svs =
      V.SymbolicValueId.Set.union (snd (abs_meta_svs abs)) ctx.other_groups_svs
    in
    translate_expr e { ctx with other_groups_svs }

and translate_end_abstraction_join_or_loop (ectx : C.eval_ctx) (abs : V.abs)
    (abs_level : abs_level) (e : S.expr) (ctx : bs_ctx) : texpr =
  let span = ctx.span in
  (* The continuation is a single function of the inputs at all the
     sub-abstraction levels, in the order of the values of the abstraction
     (see {!InterpAbs.add_abs_cont_to_abs}): a sub-abstraction of a higher
     level only receives inputs, which we use when the level 0 ends *)
  if abs_level > 0 then (
    let ctx, outputs = abs_to_given_back None abs abs_level ctx in
    [%cassert] span (outputs = []) "Unimplemented";
    translate_expr e ctx)
  else
  let abs =
    {
      abs with
      avalues = List.map ValuesUtils.tavalue_level_component abs.avalues;
    }
  in
  (* Compute the input and output values *)
  let back_inputs = abs_to_consumed ctx ectx abs abs_level in
  let ctx, outputs = abs_to_given_back None abs abs_level ctx in
  let output = mk_simpl_tuple_pat outputs in
  (* Lookup the continuation to check if the abstraction is output by a join
     or a loop - note that it might not be there if the backward function was
     filtered because if it consumes nothing and outputs nothing *)
  let func = V.AbsId.Map.find_opt abs.abs_id ctx.abs_id_to_info in
  (* Translate the next expression *)
  let next_e ctx = translate_expr e ctx in
  (* Put everything together *)
  let inputs = back_inputs in
  let args_mplaces = List.map (fun _ -> None) inputs in
  let args =
    List.map
      (fun (arg, mp) -> mk_opt_mplace_texpr mp arg)
      (List.combine inputs args_mplaces)
  in
  match func with
  | None ->
      [%ldebug
        "No backward function found for abstraction: "
        ^ V.AbsId.to_string abs.abs_id];
      (* TODO: generalize. We should always translate the continuation expression
         directly.

         Note that we can get here when ending a loop abstraction which has
         to be ignored, but also when ending an abstraction which comes from
         converting the shared loan introduced when accessing a global value
         through a reference. *)
      [%sanity_check] span
        (V.AbsId.Set.mem abs.abs_id ctx.ignored_abs_ids
        || (back_inputs = [] && outputs = []));
      next_e ctx
  | Some { fvar = func; can_fail } ->
      [%ltrace
        let args = List.map (texpr_to_string ctx) args in
        "func: " ^ texpr_to_string ctx func ^ "\nfunc type: "
        ^ pure_ty_to_string ctx func.ty
        ^ "\n\nargs:\n" ^ String.concat "\n" args];
      let call = [%add_loc] mk_apps ctx.span func args in
      (* Introduce a match if necessary *)
      let ctx, (output, call) = decompose_let_match ctx output call in
      (* Translate the next expression and construct the let *)
      let next_e = next_e ctx in
      [%ltrace
        "About to reconstruct let-bindings:" ^ "\n- output: "
        ^ tpat_to_string ctx output ^ "\n- call: " ^ texpr_to_string ctx call
        ^ "\n- next:\n" ^ texpr_to_string ctx next_e];
      [%add_loc] mk_closed_checked_let ctx can_fail output call next_e

and translate_end_abstraction_with_cont (ectx : C.eval_ctx) (abs : V.abs)
    (abs_level : abs_level) (e : S.expr) (ctx : bs_ctx) : texpr =
  [%ldebug "abs:\n" ^ abs_to_string ctx abs];
  [%cassert] ctx.span (abs_level = 0) "Unimplemented";
  (* Translate the continuation *)
  let ctx, can_fail, output, abs_e =
    translate_ended_abs_to_texpr ctx ectx abs abs_level
  in
  [%ldebug
    "- output:\n" ^ tpat_to_string ctx output ^ "\n- abs_e:\n"
    ^ texpr_to_string ctx abs_e];
  (* Translate the next expression *)
  let next_e = translate_expr e ctx in
  (* Put everything together *)
  [%add_loc] mk_closed_checked_let ctx can_fail output abs_e next_e

and translate_global_eval (gid : A.GlobalDeclId.id) (generics : T.generic_args)
    (sval : V.symbolic_value) (e : S.expr) (ctx : bs_ctx) : texpr =
  let ctx, var = fresh_var_for_symbolic_value sval ctx in
  (* Lookup the declaration to get the type and check whether the global can fail or not *)
  let decl =
    [%unwrap_with_span] ctx.span
      (GlobalDeclId.Map.find_opt gid ctx.trans_global_decls)
      "Internal error"
  in
  [%ldebug "decl.can_fail: " ^ string_of_bool decl.can_fail];
  let generics = ctx_translate_fwd_generic_args ctx generics in
  let global_expr = { id = Global gid; generics } in
  (* We use translate_fwd_ty to translate the global type *)
  let ty = decl.ty in
  let gval = { e = Qualif global_expr; ty } in
  let e = translate_expr e ctx in
  [%add_loc] mk_closed_checked_let ctx decl.can_fail
    (mk_tpat_from_fvar None var)
    gval e

and translate_assertion (ectx : C.eval_ctx) (expected : bool) (v : V.tvalue)
    (e : S.expr) (ctx : bs_ctx) : texpr =
  let next_e = translate_expr e ctx in
  let monadic = true in
  let v = tvalue_to_texpr ctx ectx v in
  let v = if expected then v else mk_bool_not v in
  let args = [ v ] in
  let func =
    { id = FunOrOp (Fun (Pure Assert)); generics = empty_generic_args }
  in
  let func_ty = mk_arrow (TLiteral TBool) (mk_result_ty mk_unit_ty) in
  let func = { e = Qualif func; ty = func_ty } in
  let assertion = [%add_loc] mk_apps ctx.span func args in
  [%add_loc] mk_closed_checked_let ctx monadic
    (mk_ignored_pat mk_unit_ty)
    assertion next_e

and translate_expansion (p : S.mplace option) (sv : V.symbolic_value)
    (exp : S.expansion) (ctx : bs_ctx) : texpr =
  [%ldebug "expansion:\n" ^ bs_ctx_expansion_to_string ctx sv exp];
  (* Translate the scrutinee *)
  let scrutinee = symbolic_value_to_texpr ctx sv in
  let scrutinee_mplace = translate_opt_mplace (Some ctx.span) ctx.decls_ctx p in
  (* Translate the branches *)
  match exp with
  | ExpandNoBranch (sexp, e) -> (
      match sexp with
      | V.SeLiteral _ ->
          (* We do not *register* symbolic expansions to literal
             values in the symbolic ADT *)
          [%craise] ctx.span "Unreachable"
      | SeMutRef (_, nsv) | SeSharedRef (_, nsv) ->
          (* The (mut/shared) borrow type is extracted to identity: we thus simply
             introduce an reassignment *)
          let ctx, var = fresh_var_for_symbolic_value nsv ctx in
          let next_e = translate_expr e ctx in
          let monadic = false in
          [%add_loc] mk_closed_checked_let ctx monadic
            (mk_tpat_from_fvar None var)
            (mk_opt_mplace_texpr scrutinee_mplace scrutinee)
            next_e
      | SeAdt _ ->
          (* Should be in the [ExpandAdt] case *)
          [%craise] ctx.span "Unreachable")
  | ExpandAdt branches -> (
      (* We don't do the same thing if there is a branching or not *)
      match branches with
      | [] -> [%craise] ctx.span "Unreachable"
      | [ (variant_id, svl, branch) ]
        when not
               (TypesUtils.ty_is_custom_adt sv.V.sv_ty
               && !Config.always_deconstruct_adts_with_matches) ->
          (* There is exactly one branch: no branching.

             We can decompose the ADT value with a let-binding, unless
             the backend doesn't support this (see {!Config.always_deconstruct_adts_with_matches}):
             we *ignore* this branch (and go to the next one) if the ADT is a custom
             adt, and [always_deconstruct_adts_with_matches] is true.
          *)
          translate_ExpandAdt_one_branch sv scrutinee scrutinee_mplace
            variant_id svl branch ctx
      | branches ->
          let translate_branch (variant_id : T.VariantId.id option)
              (svl : V.symbolic_value list) (branch : S.expr) : match_branch =
            let ctx, vars = fresh_vars_for_symbolic_values svl ctx in
            let vars = List.map (fun x -> mk_tpat_from_fvar None x) vars in
            let pat_ty = scrutinee.ty in
            let pat = mk_adt_pat pat_ty variant_id vars in
            let branch = translate_expr branch ctx in
            close_branch ctx.span pat branch
          in
          let branches =
            List.map (fun (vid, svl, e) -> translate_branch vid svl e) branches
          in
          let e =
            Switch
              (mk_opt_mplace_texpr scrutinee_mplace scrutinee, Match branches)
          in
          (* There should be at least one branch *)
          let branch = List.hd branches in
          let ty = branch.branch.ty in
          (* Sanity check *)
          [%ldebug
            "translated branches:\n"
            ^ String.concat "\n\n"
                (List.map
                   (fun (b : match_branch) ->
                     "- branch (ty: "
                     ^ pure_ty_to_string ctx b.branch.ty
                     ^ ":\n"
                     ^ match_branch_to_string ctx b)
                   branches)];
          [%sanity_check] ctx.span
            (List.for_all (fun br -> br.branch.ty = ty) branches);
          (* Return *)
          { e; ty })
  | ExpandBool (true_e, false_e) ->
      (* We don't need to update the context: we don't introduce any
         new values/variables *)
      let true_e = translate_expr true_e ctx in
      let false_e = translate_expr false_e ctx in
      let e =
        Switch
          (mk_opt_mplace_texpr scrutinee_mplace scrutinee, If (true_e, false_e))
      in
      let ty = true_e.ty in
      [%ltrace
        "true_e.ty: "
        ^ pure_ty_to_string ctx true_e.ty
        ^ "\n\nfalse_e.ty: "
        ^ pure_ty_to_string ctx false_e.ty
        ^ "\n\n- true_e:\n" ^ texpr_to_string ctx true_e ^ " \n\nfalse_e:\n"
        ^ texpr_to_string ctx false_e];
      [%sanity_check] ctx.span (ty = false_e.ty);
      { e; ty }
  | ExpandInt (int_ty, branches, otherwise) ->
      let translate_branch ((v, branch_e) : V.integer_value * S.expr) :
          match_branch =
        (* We don't need to update the context: we don't introduce any
           new values/variables *)
        let branch = translate_expr branch_e ctx in
        let pat = mk_tpat_from_literal (VScalar v) in
        close_branch ctx.span pat branch
      in
      let branches = List.map translate_branch branches in
      let otherwise = translate_expr otherwise ctx in
      let pat_ty =
        TLiteral (translate_literal_type (TypesUtils.integer_as_scalar int_ty))
      in
      let otherwise_pat : tpat = { pat = PIgnored; ty = pat_ty } in
      let otherwise : match_branch =
        { pat = otherwise_pat; branch = otherwise }
      in
      let all_branches = List.append branches [ otherwise ] in
      let e =
        Switch
          (mk_opt_mplace_texpr scrutinee_mplace scrutinee, Match all_branches)
      in
      let ty = otherwise.branch.ty in
      [%sanity_check] ctx.span
        (List.for_all (fun (br : match_branch) -> br.branch.ty = ty) branches);
      { e; ty }

(* Translate and [ExpandAdt] when there is no branching (i.e., one branch).

   We generate something of the shape:
   {[
     let Cons x0 ... xn = y in
     ...
   ]}
*)
and translate_ExpandAdt_one_branch (sv : V.symbolic_value) (scrutinee : texpr)
    (scrutinee_mplace : mplace option) (variant_id : variant_id option)
    (svl : V.symbolic_value list) (branch : S.expr) (ctx : bs_ctx) : texpr =
  (* TODO: always introduce a match, and use micro-passes to turn the
     the match into a let? *)
  let adt = TypesUtils.ty_as_adt sv.V.sv_ty in
  let ctx, vars = fresh_vars_for_symbolic_values svl ctx in
  let branch = translate_expr branch ctx in
  match adt.builtin with
  | None ->
      let lvars = List.map (fun v -> mk_tpat_from_fvar None v) vars in
      let lv = mk_adt_pat scrutinee.ty variant_id lvars in
      let monadic = false in
      [%add_loc] mk_closed_checked_let ctx monadic lv
        (mk_opt_mplace_texpr scrutinee_mplace scrutinee)
        branch
  | Some TTuple ->
      let vars = List.map (fun x -> mk_tpat_from_fvar None x) vars in
      let monadic = false in
      [%add_loc] mk_closed_checked_let ctx monadic (mk_simpl_tuple_pat vars)
        (mk_opt_mplace_texpr scrutinee_mplace scrutinee)
        branch
  | Some TBox ->
      (* There should be exactly one variable *)
      let var =
        match vars with
        | [ v ] -> v
        | _ -> [%craise] ctx.span "Unreachable"
      in
      (* We simply introduce an assignment - the box type is the
       * identity when extracted ([box a = a]) *)
      let monadic = false in
      [%add_loc] mk_closed_checked_let ctx monadic
        (mk_tpat_from_fvar None var)
        (mk_opt_mplace_texpr scrutinee_mplace scrutinee)
        branch
  | Some TStr ->
      (* We can't expand those values: we can access the fields only
       * through the functions provided by the API (note that we don't
       * know how to expand values like vectors or arrays, because they have a variable number
       * of fields!) *)
      [%craise] ctx.span "Attempt to expand a non-expandable value"

and translate_intro_symbolic (ectx : C.eval_ctx) (p : S.mplace option)
    (sv : V.symbolic_value) (v : S.value_aggregate) (e : S.expr) (ctx : bs_ctx)
    : texpr =
  [%ltrace "- value aggregate: " ^ S.show_value_aggregate v];
  let mplace = translate_opt_mplace (Some ctx.span) ctx.decls_ctx p in

  (* Introduce a fresh variable for the symbolic value. *)
  let ctx, var = fresh_var_for_symbolic_value sv ctx in

  (* Translate the next expression *)
  let next_e = translate_expr e ctx in

  (* Translate the value: there are several cases, depending on whether this
     is a "regular" let-binding, an array aggregate, a const generic or
     a trait associated constant.
  *)
  let v, monadic =
    match v with
    | VaSingleValue v -> (tvalue_to_texpr ctx ectx v, false)
    | VaArray values ->
        (* We use a struct update to encode the array aggregate, in order
           to preserve the structure and allow generating code of the shape
           `[x0, ...., xn]` *)
        let values = List.map (tvalue_to_texpr ctx ectx) values in
        let values = FieldId.mapi (fun fid v -> (fid, v)) values in
        let su : struct_update =
          { struct_id = TBuiltin TArray; init = None; updates = values }
        in
        ({ e = StructUpdate su; ty = var.ty }, false)
    | VaCgValue cg_id -> ({ e = CVar cg_id; ty = var.ty }, false)
    | VaTraitConstValue (trait_ref, const_id) ->
        let trait_ref =
          translate_fwd_trait_ref (Some ctx.span) ctx.decls_ctx trait_ref
        in
        let qualif_id = TraitConst (trait_ref, const_id) in
        let qualif = { id = qualif_id; generics = empty_generic_args } in
        let ty = mk_result_ty var.ty in
        ({ e = Qualif qualif; ty }, true)
    | VaDiscriminant adt_sv ->
        (* Discriminant read *)
        let adt_ty = ctx_translate_fwd_ty ctx adt_sv.sv_ty in
        let qualif_id = FunOrOp (Fun (Pure Discriminant)) in
        let qualif =
          { id = qualif_id; generics = mk_generic_args_from_types [ adt_ty ] }
        in
        let qualif : texpr =
          { e = Qualif qualif; ty = mk_arrow adt_ty var.ty }
        in
        let e =
          [%add_loc] mk_app ctx.span qualif (symbolic_value_to_texpr ctx adt_sv)
        in
        (e, false)
    | VaDynTrait (v, trait_ref) ->
        let v = tvalue_to_texpr ctx ectx v in
        let dyn_ty = var.ty in
        let trait_ref =
          translate_fwd_trait_ref (Some ctx.span) ctx.decls_ctx trait_ref
        in
        let qualif_id = MkDynTrait trait_ref in
        let qualif = { id = qualif_id; generics = empty_generic_args } in
        let qualif : texpr = { e = Qualif qualif; ty = mk_arrow v.ty dyn_ty } in
        let e = [%add_loc] mk_app ctx.span qualif v in
        (e, false)
    | VaFnDef _ ->
        (* A function item doesn't hold any value (see the translation of
           [TFnDef]) *)
        (mk_unit_texpr, false)
  in

  (* Make the let-binding *)
  let var = mk_tpat_from_fvar mplace var in
  [%add_loc] mk_closed_checked_let ctx monadic var v next_e

and translate_forward_end (return_value : (C.eval_ctx * V.tvalue) option)
    (_ectx : C.eval_ctx) (fwd_e : S.expr)
    (back_e : S.expr S.region_group_id_map) (ctx : bs_ctx) : texpr =
  (* Register the consumed mutable borrows to compute default values *)
  let ctx =
    match return_value with
    | None -> ctx
    | Some (ectx, v) -> register_consumed_mut_borrows ectx ctx v
  in

  let translate_one_end ctx (bid : RegionGroupId.id option) =
    let ctx = { ctx with bid } in
    let ctx, e, finish =
      match bid with
      | None ->
          (* We are translating the forward function - nothing to do *)
          (ctx, fwd_e, fun e -> e)
      | Some bid ->
          (* We need to wrap the expression in a lambda, which introduces the
             additional inputs of the backward function. *)
          let ctx, backward_inputs =
            (* We need to introduce fresh variables for the additional inputs,
               because they are locally introduced in a lambda. *)
            let back_sg = RegionGroupId.Map.find bid ctx.sg.fun_ty.back_sg in
            let ctx, backward_inputs =
              let ctx = ref ctx in
              let inputs =
                List.map
                  (fun (level, inputs) ->
                    let ctx', inputs = fresh_vars inputs !ctx in
                    ctx := ctx';
                    (level, inputs))
                  back_sg.inputs
              in
              let ctx = !ctx in
              (ctx, inputs)
            in
            (* Update the functions mk_return and mk_panic *)
            let effect_info = back_sg.effect_info in
            let mk_return ctx v =
              [%sanity_check] ctx.span (v = None);
              let output =
                (* Group the variables in which we stored the values we need to give back.
                   See the explanations for the [SynthInput] case in [translate_end_abstraction] *)
                (* Note that we need to flatten the sub-abstraction levels - we put
                   the outputs corresponding to the higher levels first *)
                let backward_outputs =
                  List.map snd
                    (List.rev (AbsLevelMap.to_list ctx.backward_outputs))
                in
                let outputs =
                  List.map
                    (fun tys ->
                      mk_simpl_tuple_texpr ctx.span
                        (List.map mk_texpr_from_fvar tys))
                    backward_outputs
                in
                mk_simpl_tuple_texpr ctx.span outputs
              in
              (* Wrap in a result if the backward function can fail *)
              if effect_info.can_fail then mk_result_ok_texpr ctx.span output
              else output
            in
            let mk_panic =
              (* TODO: we should use a [Fail] function *)
              let mk_output output_ty =
                mk_result_fail_texpr_with_error_id ctx.span error_failure_id
                  output_ty
              in
              let outputs =
                (RegionGroupId.Map.find bid ctx.sg.fun_ty.back_sg).outputs
              in
              let output =
                mk_simpl_tuple_ty
                  (List.map
                     (fun (_, tys) ->
                       mk_simpl_tuple_ty (List.map (fun (_, ty) -> ty) tys))
                     outputs)
              in
              mk_output output
            in
            let ctx =
              {
                ctx with
                backward_inputs =
                  RegionGroupId.Map.add bid
                    (AbsLevelMap.of_list backward_inputs)
                    ctx.backward_inputs;
                mk_return = Some mk_return;
                mk_panic = Some mk_panic;
              }
            in
            (ctx, backward_inputs)
          in

          let e = T.RegionGroupId.Map.find bid back_e in
          let finish e =
            (* Wrap in lambdas if necessary. A staged backward function (see
               {!SymbolicToPureTypes.mk_back_ty}) receives the inputs of the
               levels below its first stage later *)
            let back_sg = RegionGroupId.Map.find bid ctx.sg.fun_ty.back_sg in
            let first_stage =
              List.fold_left
                (fun m (level, _) -> if level > 0 then max m level else m)
                0 back_sg.outputs
            in
            let inputs =
              List.flatten
                (List.map snd
                   (List.filter
                      (fun (level, _) -> level >= first_stage)
                      backward_inputs))
            in
            let places = List.map (fun _ -> None) inputs in
            mk_closed_lambdas_from_fvars ctx.span inputs places e
          in
          (ctx, e, finish)
    in
    let e = translate_expr e ctx in
    finish e
  in

  (* We need to translate the end of the forward
     function (this is the value we will return) and generate the bodies
     of the backward functions (which we will also return).

     Update the current state with the additional state received by the backward
     function, if needs be, and lookup the proper expression.
  *)

  (* Compute the output of the forward function *)
  let fwd_effect_info = ctx.sg.fun_ty.fwd_info.effect_info in
  let ctx, pure_fwd_var = fresh_var None ctx.sg.fun_ty.fwd_output ctx in
  let fwd_e = translate_one_end ctx None in
  [%ldebug
    "- fwd_effect_info: "
    ^ show_fun_effect_info fwd_effect_info
    ^ "\n- fwd_e: " ^ texpr_to_string ctx fwd_e];

  (* If we reached a loop: if we are *inside* a loop, we need to ignore the
       backward functions which are not associated to region abstractions.

     Also note that we don't translate the backward functions which are
     filtered (because they have no inputs and no outputs, see
     {!compute_back_tys}): this is not only an optimization, as the
     translation of those can fail. For instance, the backward function for
     the static region often has no inputs and no outputs (because the static
     region is often used only for shared borrows), but its body may contain
     sub-abstractions which we don't support yet.
    *)
  let back_el =
    List.map2
      (fun ((gid, _) : RegionGroupId.id * back_sg_info) back_ty ->
        match back_ty with
        | None -> None
        | Some _ -> Some (translate_one_end ctx (Some gid)))
      (RegionGroupId.Map.bindings ctx.sg.fun_ty.back_sg)
      (compute_back_tys ctx.sg.fun_ty)
  in

  (* Compute whether the backward expressions should be evaluated straight
     away or not (i.e., if we should bind them with monadic let-bindings
     or not). We evaluate them straight away if they can fail and have no
     inputs. *)
  let evaluate_backs =
    List.map
      (fun (sg : back_sg_info) ->
        if !Config.simplify_merged_fwd_backs then
          sg.inputs = [] && sg.effect_info.can_fail
        else false)
      (RegionGroupId.Map.values ctx.sg.fun_ty.back_sg)
  in

  (* Introduce variables for the backward functions.
       We lookup the LLBC definition in an attempt to derive pretty names
       for those functions. *)
  let _, back_vars = fresh_back_vars_for_current_fun ctx in

  (* Create the return expressions *)
  let vars =
    let back_vars = List.filter_map (fun x -> x) back_vars in
    if ctx.sg.fun_ty.fwd_info.ignore_output then back_vars
    else pure_fwd_var :: back_vars
  in
  let vars = List.map mk_texpr_from_fvar vars in
  let ret = mk_simpl_tuple_texpr ctx.span vars in
  let ret =
    [%unwrap_with_span] ctx.span ctx.mk_return "Internal error" ctx (Some ret)
  in

  (* Introduce all the let-bindings *)

  (* Combine:
     - the backward variables
     - whether we should evaluate the expression for the backward function
       (i.e., should we use a monadic let-binding or not - we do if the
       backward functions don't have inputs and can fail)
     - the expressions for the backward functions
    *)
  let back_vars_els =
    List.filter_map
      (fun (v, (eval, el)) ->
        match v with
        | None -> None
        | Some v -> Some (v, eval, Option.get el))
      (List.combine back_vars (List.combine evaluate_backs back_el))
  in
  let e =
    List.fold_right
      (fun (var, evaluate, back_e) e ->
        [%add_loc] mk_closed_checked_let ctx evaluate
          (mk_tpat_from_fvar None var)
          back_e e)
      back_vars_els ret
  in
  [%ldebug "next:\n" ^ texpr_to_string ctx e];

  (* Bind the expression for the forward output *)
  let pat = mk_tpat_from_fvar None pure_fwd_var in
  [%add_loc] mk_closed_checked_let ctx fwd_effect_info.can_fail pat fwd_e e

and translate_loop (loop : S.loop) (ctx0 : bs_ctx) : texpr =
  [%ldebug symbolic_loop_to_string ctx0 loop];

  let ctx = ctx0 in
  let loop_id = V.LoopId.Map.find loop.loop_id ctx.loop_ids_map in

  (* Some helpers *)
  let translate_input_abs (absl : V.abs_id list)
      (abs_to_value : V.abs V.AbsId.Map.t) : texpr list =
    let input_abs =
      List.map (fun abs_id -> V.AbsId.Map.find abs_id abs_to_value) absl
    in
    List.filter_map (translate_abs_to_cont ctx loop.ctx) input_abs
  in
  let translate_input_values (vl : V.symbolic_value list)
      (symb_to_value : V.tvalue V.SymbolicValueId.Map.t) : texpr list =
    let input_values =
      List.map
        (fun (sv : V.symbolic_value) ->
          V.SymbolicValueId.Map.find sv.sv_id symb_to_value)
        vl
    in
    List.map (tvalue_to_texpr ctx loop.ctx) input_values
  in
  (* Introduce the binders for the inputs of the loop body, which come from
     the fixed point (see {!bind_outputs}) *)
  let body_ctx, input_abs_vars = bind_output_abs ctx0 loop.input_abs in
  let body_ctx, body_input_values =
    bind_outputs body_ctx loop.fp_ctx loop.input_svalues
  in
  let body_inputs =
    {
      values = List.map snd body_input_values;
      abs = List.map Option.is_some input_abs_vars;
    }
  in
  let input_conts =
    List.map (mk_tpat_from_fvar None) (List.filter_map Fun.id input_abs_vars)
  in
  let input_value_pats =
    List.map (fun (var, _) -> mk_tpat_from_fvar None var) body_input_values
  in

  (* Translate the loop input abstractions *)
  let input_abs =
    translate_input_abs
      (List.map (fun a -> a.V.abs_id) loop.input_abs)
      loop.input_abs_to_abs
  in

  (* Translate the loop input values *)
  let input_svalue_values =
    translate_input_values loop.input_svalues loop.input_value_to_value
  in
  let input_values =
    List.map
      (function
        | OutValue i -> List.nth input_svalue_values i
        | OutStruct (var, e, indices) ->
            out_struct_value var e indices input_svalue_values)
      body_inputs.values
  in
  let inputs = input_abs @ input_values in
  [%ldebug
    "- loop input abstractions:\n "
    ^ String.concat "\n\n"
        (List.map (abs_to_string ctx)
           (V.AbsId.Map.values loop.input_abs_to_abs))
    ^ "\n\n- loop input values:\n"
    ^ String.concat "\n"
        (List.map (tvalue_to_string ctx)
           (V.SymbolicValueId.Map.values loop.input_value_to_value))
    ^ "\n\n- loop translated inputs:\n"
    ^ String.concat "\n\n" (List.map (texpr_to_string ctx) inputs)];

  (* Introduce the binders for the outputs of the loop at each exit, and
     translate the expression following the exit. Every exit starts from the
     context before the loop: the exits may share symbolic values (the values
     the loop doesn't modify), which each exit binds to its own outputs. *)
  let invariant_exit_values = loop_invariant_exit_values loop in
  let exit_outputs =
    List.map
      (fun (exit : S.loop_exit_info) ->
        let ctx, exit_abs = bind_output_abs ctx exit.exit_abs in
        let ctx, exit_values =
          bind_outputs ctx exit.exit_ctx exit.exit_svalues
        in
        (* The outputs which are inputs the loop doesn't modify are the values
           the loop receives *)
        let invariant = List.assoc exit.exit invariant_exit_values in
        let invariant_values, exit_values =
          List.partition_map
            (fun ((var : fvar), out) ->
              match out with
              | OutValue k when Collections.IntMap.mem k invariant ->
                  let j = Collections.IntMap.find k invariant in
                  Left (var.id, List.nth input_svalue_values j)
              | _ -> Right (var, out))
            exit_values
        in
        let exit_e =
          texpr_subst_fvars
            (FVarId.Map.of_list invariant_values)
            (translate_expr exit.exit_expr ctx)
        in
        (* The exit only outputs what the expression after it reads *)
        let exit_values, exit_abs, exit_e =
          select_read_outputs exit_values exit_abs exit_e
        in
        let exit_e = destructure_outputs ctx exit_values exit_e in
        let outputs =
          {
            values = List.map snd exit_values;
            abs = List.map Option.is_some exit_abs;
          }
        in
        let pats =
          List.map (mk_tpat_from_fvar None)
            (List.map fst exit_values @ List.filter_map Fun.id exit_abs)
        in
        ( pats,
          mk_simpl_tuple_pat pats,
          exit_e,
          (List.length exit_values, outputs) ))
      loop.exits
  in
  let output_tys =
    List.map (fun (_, (pat : tpat), _, _) -> pat.ty) exit_outputs
  in
  let num_exit_values =
    List.map (fun (_, _, _, (n, _)) -> n) exit_outputs
  in
  (* If the loop has several exits, it outputs the sum of the outputs at the
     exits *)
  let break_ty = mk_sums_ty ctx.span output_tys in

  [%ldebug
    "- loop translated outputs:\n"
    ^ String.concat "\n"
        (List.map (fun (_, pat, _, _) -> tpat_to_string ctx pat) exit_outputs)];

  (* Translate the body *)
  let loop_body =
    let ctx = body_ctx in

    (* Update [mk_panic], [mk_return] and the exit handlers *)
    let continue_ty = List.map (fun (e : texpr) -> e.ty) inputs in
    let continue_ty = mk_simpl_tuple_ty continue_ty in
    [%ldebug
      "- continue_ty:\n"
      ^ pure_ty_to_string ctx continue_ty
      ^ "\n- break_ty: "
      ^ pure_ty_to_string ctx break_ty];
    let mk_panic =
      mk_loop_result_fail_texpr_with_error_id ctx.span continue_ty break_ty
        error_failure_id
    in
    let exit_handlers : exit_handler list =
      [
        {
          target = ExitLoopContinue;
          payload_ty = continue_ty;
          deliver = (fun ctx v -> mk_continue_texpr ctx.span v break_ty);
        };
      ]
      @ List.mapi
          (fun i (exit : S.loop_exit_info) : exit_handler ->
            {
              target = ExitLoop exit.exit;
              payload_ty = List.nth output_tys i;
              deliver =
                (fun ctx v ->
                  mk_break_texpr ctx.span continue_ty
                    (mk_sums_inject ctx.span output_tys i v));
            })
          loop.exits
    in
    let exit_outputs =
      ((S.ExitLoopContinue, body_inputs)
      :: List.map2
           (fun (exit : S.loop_exit_info) (_, _, _, (_, outputs)) ->
             (S.ExitLoop exit.exit, outputs))
           loop.exits exit_outputs)
      @ ctx.exit_outputs
    in
    let ctx =
      {
        ctx with
        mk_panic = Some mk_panic;
        mk_return = None;
        exit_handlers;
        exit_outputs;
      }
    in

    (* Translate the body *)
    let body =
      destructure_outputs ctx body_input_values
        (translate_expr loop.loop_expr ctx)
    in

    (* Put everything together *)
    let inputs = input_conts @ input_value_pats in

    (* We need to close the binders *)
    let inputs, loop_body = close_binders ctx.span inputs body in
    { inputs; loop_body }
  in

  (* Make the loop expression *)
  let loop_e : loop =
    {
      loop_id;
      span = loop.span;
      output_tys =
        (match exit_outputs with
        | [ (outputs, _, _, _) ] -> List.map (fun (p : tpat) -> p.ty) outputs
        | _ -> [ break_ty ]);
      num_output_values =
        (match num_exit_values with
        | [ n ] -> n
        | _ -> 1);
      inputs = input_abs @ input_values;
      num_input_conts = List.length input_abs;
      loop_body;
      to_rec = false;
    }
  in
  [%sanity_check] loop.span
    (List.length loop_e.loop_body.inputs = List.length loop_e.inputs);
  let loop_ty = mk_result_ty break_ty in
  let loop_e : texpr = { e = Loop loop_e; ty = loop_ty } in

  [%ltrace
    "- loop expression:\n" ^ texpr_to_string ctx loop_e ^ "\n\n- num inputs: "
    ^ string_of_int (List.length inputs)];

  (* Create the let-binding, and dispatch the output to the exits *)
  match exit_outputs with
  | [ (_, output, exit_e, _) ] ->
      [%add_loc] mk_closed_checked_let ctx true output loop_e exit_e
  | _ ->
      let ctx, x = fresh_var None break_ty ctx in
      [%add_loc] mk_closed_checked_let ctx true
        (mk_tpat_from_fvar None x)
        loop_e
        (mk_sums_match ctx (mk_texpr_from_fvar x)
           (List.map (fun (_, pat, exit_e, _) -> (pat, exit_e)) exit_outputs))

and translate_continue_break (ctx : bs_ctx) (target : S.exit_target)
    (ectx : C.eval_ctx) (_loop_id : V.loop_id) (input_values : V.tvalue list)
    (input_abs : V.abs list) : texpr =
  let values, conts =
    translate_exit_outputs ctx target ectx input_values input_abs
  in
  (* Note that the order between the values and the continuations is not the same
     depending on whether we reach a break or a continue *)
  let outputs =
    match target with
    | ExitLoopContinue -> conts @ values
    | _ -> values @ conts
  in
  let output = mk_simpl_tuple_texpr ctx.span outputs in
  deliver_exit ctx target output

and translate_let (ctx0 : bs_ctx) (lete : S.let_expr) : texpr =
  let ctx = ctx0 in

  (* Introduce the binders for the outputs *)
  let ctx, out_abs = bind_output_abs ctx lete.out_abs in
  let ctx, out_values = bind_outputs ctx lete.joined_ctx lete.out_svalues in

  (* Translate the next expression: the branches only deliver the outputs it
     reads *)
  let next_e = translate_expr lete.next_expr ctx in
  let out_values, out_abs, next_e =
    select_read_outputs out_values out_abs next_e
  in
  let next_e = destructure_outputs ctx out_values next_e in
  let own_outputs =
    { values = List.map snd out_values; abs = List.map Option.is_some out_abs }
  in
  let outputs =
    List.map (mk_tpat_from_fvar None)
      (List.map fst out_values @ List.filter_map Fun.id out_abs)
  in
  let output = mk_simpl_tuple_pat outputs in

  [%ldebug
    "- output values:\n"
    ^ String.concat "\n"
        (List.map (symbolic_value_to_string ctx) lete.out_svalues)
    ^ "\n\n- output abstractions:\n"
    ^ String.concat "\n\n" (List.map (abs_to_string ctx) lete.out_abs)
    ^ "\n\n- translated outputs:\n"
    ^ String.concat "\n" (List.map (tpat_to_string ctx) outputs)];

  (* The branches of the bound expression which reach the join deliver the
     outputs. If some branches exit to other targets (see
     {!SymbolicAst.exit_target}), the bound expression evaluates to the sum of
     the outputs and of the value delivered to the exit target: the payload,
     which is itself the (right-nested) sum of the values of the exit targets.
     The let-binding then forwards the payload to the handler of the exit
     target in the current context. *)
  let own = S.ExitJoin lete.join_id in
  let exits =
    List.map
      (fun target ->
        [%unwrap_with_span] ctx.span
          (List.find_opt
             (fun (h : exit_handler) -> h.target = target)
             ctx.exit_handlers)
          "No handler for the exit target")
      lete.exits
  in
  let bound_tys =
    output.ty :: List.map (fun (h : exit_handler) -> h.payload_ty) exits
  in
  let bound_ty = mk_sums_ty ctx.span bound_tys in

  (* Translate the bound expression *)
  let bound_e =
    let mk_ok (v : texpr) : texpr = mk_result_ok_texpr ctx.span v in
    let own_handler : exit_handler =
      {
        target = own;
        payload_ty = output.ty;
        deliver = (fun ctx v -> mk_ok (mk_sums_inject ctx.span bound_tys 0 v));
      }
    in
    let exit_handlers =
      List.mapi
        (fun i (h : exit_handler) ->
          {
            h with
            deliver =
              (fun ctx v -> mk_ok (mk_sums_inject ctx.span bound_tys (i + 1) v));
          })
        exits
    in
    (* Update the [mk_panic] and [mk_return] functions. A return in the
       bound expression is translated as from the function (see
       {!deliver_return}) *)
    let mk_panic =
      mk_result_fail_texpr_with_error_id ctx.span error_failure_id bound_ty
    in
    let ctx =
      {
        ctx with
        mk_panic = Some mk_panic;
        mk_return =
          (if List.mem S.ExitReturn lete.exits then ctx.mk_return else None);
        exit_handlers = own_handler :: exit_handlers;
        exit_outputs = (own, own_outputs) :: ctx.exit_outputs;
      }
    in

    (* Translate the bound expression *)
    translate_expr lete.bound_expr ctx
  in
  [%ltrace "- bound expression:\n" ^ texpr_to_string ctx bound_e];

  (* Create the let-binding *)
  if exits <> [] then
    (* [let x <- bound_e in match x with | inl output => next_e | inr p => ...],
       where we forward the payload [p] to the handlers of the current context *)
    let ctx, x = fresh_var None bound_ty ctx in
    let ctx, exit_branches =
      List.fold_left_map
        (fun ctx (h : exit_handler) ->
          let ctx, v = fresh_var None h.payload_ty ctx in
          (ctx, (mk_tpat_from_fvar None v, h.deliver ctx (mk_texpr_from_fvar v))))
        ctx exits
    in
    [%add_loc] mk_closed_checked_let ctx true
      (mk_tpat_from_fvar None x)
      bound_e
      (mk_sums_match ctx (mk_texpr_from_fvar x)
         ((output, next_e) :: exit_branches))
  else [%add_loc] mk_closed_checked_let ctx true output bound_e next_e

and translate_join (ctx : bs_ctx) (join_id : S.symbolic_expr_id)
    (ectx : C.eval_ctx) (input_values : V.tvalue list) (input_abs : V.abs list)
    : texpr =
  let target = S.ExitJoin join_id in
  let values, conts =
    translate_exit_outputs ctx target ectx input_values input_abs
  in
  let output = mk_simpl_tuple_texpr ctx.span (values @ conts) in
  deliver_exit ctx target output

(** Translate the symbolic values and the abstractions delivered to an exit
    target into the values and the continuations it outputs (see
    {!bind_outputs}) *)
and translate_exit_outputs (ctx : bs_ctx) (target : S.exit_target)
    (ectx : C.eval_ctx) (input_values : V.tvalue list) (input_abs : V.abs list)
    : texpr list * texpr list =
  [%ldebug
    "- input_values:\n"
    ^ String.concat "\n" (List.map (tvalue_to_string ctx) input_values)
    ^ "\n- input_abs:\n"
    ^ String.concat "\n\n" (List.map (abs_to_string ctx) input_abs)];
  let outputs = List.assoc target ctx.exit_outputs in
  let conts =
    List.filter_map
      (fun (abs, output) ->
        if output then translate_abs_to_cont ctx ectx abs else None)
      (List.combine input_abs outputs.abs)
  in
  let values = List.map (tvalue_to_texpr ctx ectx) input_values in
  [%ldebug
    "- translated values:\n"
    ^ String.concat "\n" (List.map (texpr_to_string ctx) values)
    ^ "\n- translated abs:\n"
    ^ String.concat "\n\n" (List.map (texpr_to_string ctx) conts)];
  let values =
    List.map
      (function
        | OutValue i -> List.nth values i
        | OutStruct (var, e, indices) -> out_struct_value var e indices values)
      outputs.values
  in
  (values, conts)

(** Deliver a value to an exit target from the current position *)
and deliver_exit (ctx : bs_ctx) (target : S.exit_target) (v : texpr) : texpr =
  let handler =
    [%unwrap_with_span] ctx.span
      (List.find_opt
         (fun (h : exit_handler) -> h.target = target)
         ctx.exit_handlers)
      "No handler for the exit target"
  in
  handler.deliver ctx v

(** Deliver the output of the function, computed as if we were returning from
    the function (see {!translate_forward_end}), to the return target. *)
and deliver_return (ctx : bs_ctx) (output : texpr) : texpr =
  if ctx.sg.fun_ty.fwd_info.effect_info.can_fail then
    (* The output lives in the error monad: bind it *)
    let return_ty = compute_raw_output_ty_from_decomposed ctx.sg.fun_ty in
    let ctx, v = fresh_var None return_ty ctx in
    [%add_loc] mk_closed_checked_let ctx true
      (mk_tpat_from_fvar None v)
      output
      (deliver_exit ctx ExitReturn (mk_texpr_from_fvar v))
  else deliver_exit ctx ExitReturn output

and translate_substitute_abs_ids (ctx : bs_ctx) (eid : S.symbolic_expr_id)
    (aids : V.abs_id V.AbsId.Map.t) (e : S.expr) : texpr =
  [%ldebug "symbolic expression id: " ^ S.SymbolicExprId.to_string eid];
  (* We need to update the information we have in the various maps of the context *)
  let { abs_id_to_info; ignored_abs_ids; _ } = ctx in
  let update (aid : V.AbsId.id) : V.AbsId.id =
    match V.AbsId.Map.find_opt aid aids with
    | Some aid -> aid
    | None -> aid
  in

  (* *)
  let abs_id_to_info' =
    V.AbsId.Map.of_list
      ((List.map (fun (aid, x) -> (update aid, x)))
         (V.AbsId.Map.bindings abs_id_to_info))
  in
  (* Check for collisions *)
  [%sanity_check] ctx.span
    (V.AbsId.Map.cardinal abs_id_to_info = V.AbsId.Map.cardinal abs_id_to_info');

  (* *)
  let ignored_abs_ids' = V.AbsId.Set.map update ignored_abs_ids in
  (* Check for collisions *)
  [%sanity_check] ctx.span
    (V.AbsId.Set.cardinal ignored_abs_ids
    = V.AbsId.Set.cardinal ignored_abs_ids');

  (* Translate the next expression with the updated context *)
  let ctx =
    {
      ctx with
      abs_id_to_info = abs_id_to_info';
      ignored_abs_ids = ignored_abs_ids';
    }
  in
  translate_expr e ctx

and translate_emeta (meta : S.emeta) (e : S.expr) (ctx : bs_ctx) : texpr =
  let ctx, meta =
    match meta with
    | S.Assignment (ectx, lp, rv, rp) ->
        let lp = translate_mplace (Some ctx.span) ctx.decls_ctx lp in
        let rv = tvalue_to_texpr ctx ectx rv in
        let rp = translate_opt_mplace (Some ctx.span) ctx.decls_ctx rp in
        (ctx, Some (Assignment (lp, rv, rp)))
    | S.Snapshot (mid, ectx) ->
        [%ldebug
          "Translating snapshot: meta id: m@" ^ Values.MetaId.to_string mid];
        let infos = eval_ctx_to_symbolic_assignments_info ctx ectx in
        let infos =
          List.map (fun (fv, s) -> (mk_texpr_from_fvar fv, s)) infos
        in
        (* Filter the information to remove the redundant bits *)
        let infos =
          List.filter
            (fun x -> not (MetaSymbPlaceSet.mem x ctx.meta_symb_places))
            infos
        in
        let ctx =
          {
            ctx with
            meta_symb_places =
              MetaSymbPlaceSet.add_list infos ctx.meta_symb_places;
          }
        in
        let infos = if infos <> [] then Some (SymbolicPlaces infos) else None in
        (ctx, infos)
  in
  let next_e = translate_expr e ctx in
  match meta with
  | Some meta ->
      let e = Meta (meta, next_e) in
      let ty = next_e.ty in
      { e; ty }
  | None -> next_e
