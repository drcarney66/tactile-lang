//! Kernel-evaluable Core well-formedness (`wf`) and token-region disjointness (`pcb/blk/wf.tl`).
//!
//! Ghost-only checker predicates and metatheory theorems bound 1-to-1 to `pcb/lean/Wf.lean`
//! (`Pcb.contains_token`, `Pcb.wfTypes`, `Pcb.t9DeriveKey`, `Pcb.opMatchesPrimKey`,
//! `Pcb.wfFoldedWrap`, `Pcb.wfCutSetAcyclic`, `Pcb.wfFun`, `Pcb.wfProg`, `Pcb.wf`,
//! `Pcb.wf_tokens_disjoint`, `Pcb.wf_tokens_disjoint_ret`, `Pcb.wf_tokens_disjoint_noTokArgs`).
//!
//! `wf` enforces:
//! 1. Closed blocks, operand bounds, word literal bounds (`n < 2^w`), and zero conjured literal tokens;
//! 2. Exact slot arities and types across every `CoreOp`, call, and terminator;
//! 3. Single-use linear slot tracking (`Take` vs `Get`, path-complete `live_lin == 0`) and consumed
//!    `SetField`/`Update` operands;
//! 4. `(SurfTag, TyShape) -> PrimKey` derivation and re-verification of folded `Div`/`Rem`/shifts;
//! 5. O(1) packed `Nat` bitset coverage of `sites` for every checked op, call, and explicit `Trap`;
//! 6. `HeadSpec` cut-set acyclicity of every block-graph cycle and `FreshTok` on token-returning externs.

use crate::blk::sem::{Out, run_fun};
use crate::blk::syntax::{Block, Edge, ExternId, ExternSig, Fun, Opnd, Prog, Term};
use crate::corelang::dialect::CoreD;
use crate::corelang::ext::Exts;
use crate::corelang::ops::CoreOp;
use crate::corelang::tags::{PrimKey, SurfTag};
use crate::corelang::tok::{val_has_tok_bool, vals_disjoint};
use crate::corelang::trace::{CoreTrace, Oracle, oracle_keeps_ext};
use crate::corelang::types::{TyIx, TyShape};
use crate::corelang::val::Val;
use crate::dialect::FunId;
use crate::radix::Radix;
use crate::tree::Tree;
use lang::ghost_num::{Nat, Prop};
use lang::option::Option;
use lang::seq::Seq;

/// Structural linearity test over the literal topological `types: Radix<TyShape>` table (`Pcb.contains_token`).
#[kernel("Pcb.contains_token")]
pub ghost fn contains_token(types: Radix<TyShape>, linear: Nat, ty: TyIx) -> bool;

/// Validates that `types` is dense (`0..types.size()`), components-first topologically ordered,
/// and consistent with packed `Nat` linearity bitset `linear` (`Pcb.wfTypes`).
#[kernel("Pcb.wfTypes")]
pub ghost fn wf_types(types: Radix<TyShape>, linear: Nat) -> bool;

/// Checks cross-function structural compatibility between caller slot type `(t_a, lin_a, ty_a)`
/// and callee slot type `(t_b, lin_b, ty_b)` (`Pcb.typesCompatible`).
#[kernel("Pcb.typesCompatible")]
pub ghost fn types_compatible(
    t_a: Radix<TyShape>,
    lin_a: Nat,
    ty_a: TyIx,
    t_b: Radix<TyShape>,
    lin_b: Nat,
    ty_b: TyIx,
) -> bool;

/// Derives the unique `PrimKey` from `(SurfTag, primary operand TyShape)` (`Pcb.t9DeriveKey`).
#[kernel("Pcb.t9DeriveKey")]
pub ghost fn pin_derive_key(tag: SurfTag, arg0_shape: Option<TyShape>) -> Option<PrimKey>;

/// Verifies that `op: CoreOp` matches the derived `PrimKey`, and that `Wrap`, `Trunc`,
/// `IndexU`, and `UpdateU` carry that exact `PrimKey` (`Pcb.opMatchesPrimKey`).
#[kernel("Pcb.opMatchesPrimKey")]
pub ghost fn op_matches_prim_key(op: CoreOp, derived: PrimKey) -> bool;

/// Re-verifies constant-folded `Wrap(Div)`, `Wrap(Rem)`, `Wrap(Shl)`, and `Wrap(Shr)` against
/// literal divisor / shift-amount checks (`Pcb.wfFoldedWrap`).
#[kernel("Pcb.wfFoldedWrap")]
pub ghost fn wf_folded_wrap<Wo: Oracle, X: Exts>(
    op: CoreOp,
    args: Seq<Opnd<CoreD<Wo, X>>>,
) -> bool;

/// Validates literal `Val` bounds (`n < 2^w`, `Ptr < 2^64`, valid `Fn` target, and zero `Val::Tok`; `Pcb.wfLitVal`).
#[kernel("Pcb.wfLitVal")]
pub ghost fn wf_lit_val<Wo: Oracle, X: Exts>(p: &Prog<CoreD<Wo, X>>, v: Val) -> bool;

/// Whether a `CoreOp` is a checked trapping operation requiring a numbered entry in `Fun.sites` (`Pcb.coreOpNeedsSite`).
#[kernel("Pcb.coreOpNeedsSite")]
pub ghost fn core_op_needs_site(op: CoreOp) -> bool;

/// Folds `fd.sites` into a per-block packed `Nat` bitset in `Radix<Nat>` for O(1) site coverage checks (`Pcb.buildSitesMap`).
#[kernel("Pcb.buildSitesMap")]
pub ghost fn build_sites_map<Wo: Oracle, X: Exts>(fd: &Fun<CoreD<Wo, X>>) -> Option<Radix<Nat>>;

/// O(1) bit test checking whether program point `(blk_id, at_idx)` is covered in `sites_map` (`Pcb.hasSite`).
#[kernel("Pcb.hasSite")]
pub ghost fn has_site(sites_map: Radix<Nat>, blk_id: Nat, at_idx: Nat) -> bool;

/// Checks that a token-returning `ExternSig` carries a `SpecOp::FreshTok` freshness postcondition (`Pcb.wfExternSig`).
#[kernel("Pcb.wfExternSig")]
pub ghost fn wf_extern_sig(eid: ExternId, sig: ExternSig) -> bool;

/// Validates every imported extern signature in `externs` (`Pcb.wfExterns`).
#[kernel("Pcb.wfExterns")]
pub ghost fn wf_externs(externs: Tree<ExternId, ExternSig>) -> bool;

/// Checks by bounded sink elimination that every `HeadSpec` names an existing block and every
/// cycle of `fd.blocks` passes through at least one block carrying a `HeadSpec` (`Pcb.wfCutSetAcyclic`).
#[kernel("Pcb.wfCutSetAcyclic")]
pub ghost fn wf_cut_set_acyclic<Wo: Oracle, X: Exts>(fd: &Fun<CoreD<Wo, X>>) -> bool;

/// Validates a control-flow edge `(to, args)` and verifies `live_lin` drains to `0` (`Pcb.wfEdge`).
#[kernel("Pcb.wfEdge")]
pub ghost fn wf_edge<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    fd: &Fun<CoreD<Wo, X>>,
    num_params: Nat,
    num_res: Nat,
    slot_tys: Radix<TyIx>,
    is_lin: Nat,
    live_lin: Nat,
    dead_slots: Nat,
    edge: Edge<CoreD<Wo, X>>,
) -> bool;

/// Validates a block terminator after checking all straight-line instructions (`Pcb.wfTerm`).
#[kernel("Pcb.wfTerm")]
pub ghost fn wf_term<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    fid: FunId,
    fd: &Fun<CoreD<Wo, X>>,
    sites_map: Radix<Nat>,
    blk_id: Nat,
    at_idx: Nat,
    num_params: Nat,
    num_res: Nat,
    slot_tys: Radix<TyIx>,
    is_lin: Nat,
    live_lin: Nat,
    dead_slots: Nat,
    term: Term<CoreD<Wo, X>>,
) -> bool;

/// Validates one closed `Block` inside Core function `fd` (`Pcb.wfBlock`).
#[kernel("Pcb.wfBlock")]
pub ghost fn wf_block<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    fid: FunId,
    fd: &Fun<CoreD<Wo, X>>,
    sites_map: Radix<Nat>,
    blk_id: Nat,
    blk: &Block<CoreD<Wo, X>>,
) -> bool;

/// Validates one Core function `fd` inside program `p` (`Pcb.wfFun`).
#[kernel("Pcb.wfFun")]
pub ghost fn wf_fun<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    fid: FunId,
    fd: &Fun<CoreD<Wo, X>>,
) -> bool;

/// Whole-program Core well-formedness over `p.externs` and `p.funs` (`Pcb.wfProg`).
#[kernel("Pcb.wfProg")]
pub ghost fn wf_prog<Wo: Oracle, X: Exts>(p: &Prog<CoreD<Wo, X>>) -> bool;

/// Per-function Core well-formedness predicate `wf(p, f)` required by `no_trap_of_core_eq`
/// and `wf_tokens_disjoint` (`Pcb.wf`).
#[kernel("Pcb.wf")]
pub ghost fn wf<Wo: Oracle, X: Exts>(p: &Prog<CoreD<Wo, X>>, f: FunId) -> (ok: bool)
    ensures ok <==> (wf_prog(p) && p.funs.get(f).is_some());

/// Asserts that entry arguments `args` respect `f`'s entry block parameter token/non-token typing (`Pcb.fnArgsTokTyped`).
#[kernel("Pcb.fnArgsTokTyped")]
pub ghost fn fn_args_tok_typed<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    args: Seq<Val>,
) -> Prop;

/// Operational reachability of a live value vector `live_vals` at any reachable call entry, block entry,
/// instruction slot environment, operand vector, return vector, or tail-call point from `(p, f, args, tr0)` (`Pcb.ReachableLive`).
#[kernel("Pcb.ReachableLive")]
pub ghost fn reachable_live<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    args: Seq<Val>,
    tr0: CoreTrace,
    live_vals: Seq<Val>,
) -> Prop;

/// Every function retrieved from a `wf_prog(p)` Core program satisfies `wf_fun` (`Pcb.wf_getFun`).
#[kernel("Pcb.wf_getFun")]
pub law wf_get_fun<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    fid: FunId,
    fd: Fun<CoreD<Wo, X>>,
)
    requires wf_prog(p) == true && p.funs.get(fid) == Option::Some(fd)
    ensures wf_fun(p, fid, &fd) == true;

/// Every extern retrieved from a `wf_prog(p)` Core program satisfies `wf_extern_sig` (`Pcb.wf_getExtern`).
#[kernel("Pcb.wf_getExtern")]
pub law wf_get_extern<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    eid: ExternId,
    sig: ExternSig,
)
    requires wf_prog(p) == true && p.externs.get(eid) == Option::Some(sig)
    ensures wf_extern_sig(eid, sig) == true;

/// **Token Disjointness Theorem (`wf_tokens_disjoint`):**
/// Under any token-respecting world oracle `oracle_keeps_ext::<Wo>(p.externs)`, in a `wf` Core
/// function starting from token-typed, pairwise-disjoint entry arguments `args`, the live tokens
/// in every reachable configuration are pairwise disjoint (`Pcb.wf_tokens_disjoint`).
#[kernel("Pcb.wf_tokens_disjoint")]
pub law wf_tokens_disjoint<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    args: Seq<Val>,
    tr0: CoreTrace,
    live_vals: Seq<Val>,
)
    requires wf(p, f) == true
        && oracle_keeps_ext::<Wo>(p.externs)
        && fn_args_tok_typed(p, f, args)
        && vals_disjoint(args)
        && reachable_live(p, f, args, tr0, live_vals)
    ensures vals_disjoint(live_vals);

/// Return-vector specialization of `wf_tokens_disjoint`: every returning run of a `wf` Core
/// function yields pairwise-disjoint return tokens (`Pcb.wf_tokens_disjoint_ret`).
#[kernel("Pcb.wf_tokens_disjoint_ret")]
pub law wf_tokens_disjoint_ret<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    n: Nat,
    args: Seq<Val>,
    rets: Seq<Val>,
    tr0: CoreTrace,
    tr1: CoreTrace,
)
    requires wf(p, f) == true
        && oracle_keeps_ext::<Wo>(p.externs)
        && fn_args_tok_typed(p, f, args)
        && vals_disjoint(args)
        && run_fun(p, n, f, args, tr0) == Option::Some(Out::Ret(rets, tr1))
    ensures vals_disjoint(rets);

/// Specialization of `wf_tokens_disjoint` for token-free initial entry arguments such as `main` (`Pcb.wf_tokens_disjoint_noTokArgs`).
#[kernel("Pcb.wf_tokens_disjoint_noTokArgs")]
pub law wf_tokens_disjoint_no_tok_args<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    args: Seq<Val>,
    tr0: CoreTrace,
    live_vals: Seq<Val>,
)
    requires wf(p, f) == true
        && oracle_keeps_ext::<Wo>(p.externs)
        && (forall i: Nat { i < args.len() ==> val_has_tok_bool(args.index_at(i)) == false })
        && reachable_live(p, f, args, tr0, live_vals)
    ensures vals_disjoint(live_vals);
