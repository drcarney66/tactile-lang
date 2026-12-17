//! Ghost instantiation, dictionary-specialization, and affine inlining checker (`pcb::inst::inst`).
//!
//! Binds the Lean kernel definitions from `pcb/lean/Inst.lean` (monomorphization,
//! intra-block dictionary constant propagation, `CallInd` specialization, and affine-offset
//! call inlining fused with `wf` and structural zip checking).
//!
//! 100% ghost-only: zero executable items.

use crate::blk::syntax::{Fun, Prog};
use crate::check::{Checker, Cites, DialectBoundary, MachIface};
use crate::corelang::dialect::CoreD;
use crate::corelang::ext::Exts;
use crate::corelang::ops::{CoreOp, Tagged};
use crate::corelang::trace::Oracle;
use crate::corelang::types::TyIx;
use crate::dialect::FunId;
use crate::radix::Radix;
use crate::sim::rule::SymEnv;
use crate::spec::{FunSpec, NoTrap, no_trap};
use crate::tree::Tree;
use lang::ghost_num::{Nat, Prop};
use lang::option::Option;
use lang::seq::Seq;

/// Witness record for one inlined direct call site, including
/// `Copy::copy` and small/`open` functions.
///
/// `blk_off` and `val_off` perform pure affine renaming (`cb |-> blk_off + cb`,
/// `Param k |-> Param (val_off + k)`), `cont_blk` receives `passthrough ++ call_res`,
/// `site_off` shifts callee trap sites (`cs |-> site_off + cs`), and `dead_mask` is the
/// packed bitset of already-consumed linear caller slots `< val_off`.
#[kernel("Pcb.InlineSite")]
pub ghost struct InlineSite {
    /// Caller block id containing the inlined direct call.
    pub src_blk: Nat,
    /// Instruction index inside `src_blk` where the call occurs.
    pub src_at: Nat,
    /// Inlined callee function identifier.
    pub callee_id: FunId,
    /// Affine block-id offset applied to callee blocks (`cb |-> blk_off + cb`).
    pub blk_off: Nat,
    /// Affine value-slot offset applied to callee parameters (`Param k |-> Param (val_off + k)`).
    pub val_off: Nat,
    /// Continuation block receiving `passthrough ++ call_res` when the inlined callee returns.
    pub cont_blk: Nat,
    /// Affine trap-site offset applied to callee trap sites (`cs |-> site_off + cs`).
    pub site_off: Nat,
    /// Substituted parameter types of the inlined callee.
    pub callee_params: Radix<TyIx>,
    /// Substituted local value types of the inlined callee.
    pub callee_tys: Radix<TyIx>,
    /// Packed bitset of already-consumed linear caller slots `< val_off`.
    pub dead_mask: Nat,
}

/// Per-function witness for `inst_check`:
/// type/parameter maps, `CallInd` dictionary specializations, sequential `inlines`,
/// cited callee `NoTrap` facts, and producer-emitted `site_origins` for `inst_maps_notrap`.
#[kernel("Pcb.InstWitness")]
pub ghost struct InstWitness {
    /// Mapping from source `TyIx` indices into target `TyIx` indices.
    pub ty_map: Radix<TyIx>,
    /// Mapping from generic type parameter indices into instantiated target `TyIx` indices.
    pub param_map: Radix<TyIx>,
    /// `CallInd` dictionary specializations keyed by site/instruction index.
    pub dict_specs: Tree<Nat, FunId>,
    /// Sequential direct-call inlining witnesses applied to this function.
    pub inlines: Seq<InlineSite>,
    /// Cited callee `NoTrap` facts required by inlined callee bodies.
    pub callee_facts: Seq<NoTrap>,
    /// Producer-emitted map from target trap sites to source `(fun, site)` origins.
    pub site_origins: Tree<Nat, NoTrap>,
}

/// Apply `ty_map` elementwise to a list of Core type indices.
#[kernel("Pcb.substTyList")]
pub ghost fn subst_ty_list(ty_map: Radix<TyIx>, ts: Seq<TyIx>) -> Option<Seq<TyIx>>;

/// Check that `ty_map` maps every type shape in `src_spec` consistently into `dst_spec`
/// using `param_map` for generic type parameters and preserving linearity bits.
#[kernel("Pcb.checkTyMap")]
pub ghost fn check_ty_map(
    src_spec: &FunSpec,
    dst_spec: &FunSpec,
    param_map: Radix<TyIx>,
    ty_map: Radix<TyIx>,
) -> bool;

/// Substitute type indices in a `Tagged` Core operation, preserving canonical `Tok::Cells`
/// element `TyIx` on `Load`/`Store`/`SliceOf` so `core_step_op` is preserved identically.
#[kernel("Pcb.substTagged")]
pub ghost fn subst_tagged(ty_map: Radix<TyIx>, t: Tagged) -> Option<Tagged>;

/// Check whether `subst_tagged(ty_map, t_a)` produces an operation equal to `t_b`.
#[kernel("Pcb.checkTaggedSubst")]
pub ghost fn check_tagged_subst(ty_map: Radix<TyIx>, t_a: Tagged, t_b: Tagged) -> bool;

/// Whether a `CoreOp` can produce `Step::Trap(_)` in `core_step_op`.
#[kernel("Pcb.coreOpCanTrap")]
pub ghost fn core_op_can_trap(op: CoreOp) -> bool;

/// Linear membership check for a `(f, site)` `NoTrap` entry in `facts`.
#[kernel("Pcb.hasNoTrapInList")]
pub ghost fn has_no_trap_in_list(facts: Seq<NoTrap>, f: FunId, site: Nat) -> bool;

/// Verify that `origins` (if it records an entry for `fb_site`) maps `fb_site` to
/// `(orig_fun, orig_site)`.
#[kernel("Pcb.checkSiteOrigin")]
pub ghost fn check_site_origin(
    origins: Tree<Nat, NoTrap>,
    fb_site: Nat,
    orig_fun: FunId,
    orig_site: Nat,
) -> bool;

/// Per-function instantiation, dictionary-specialization, and affine inlining checker.
///
/// Fuses target `wf_types` / `wf_cut_set_acyclic` / `build_sites_map` checks with type and
/// dictionary substitution, `CallInd` specialization, affine-offset call inlining, and
/// single-pass linear structural zip comparison against `fb`.
#[kernel("Pcb.inst_check")]
pub ghost fn inst_check<Wo: Oracle, X: Exts>(
    inlined: &Tree<FunId, Fun<CoreD<Wo, X>>>,
    fa: &Fun<CoreD<Wo, X>>,
    fb: &Fun<CoreD<Wo, X>>,
    fi: &MachIface,
    w: &InstWitness,
    callees: &Tree<FunId, MachIface>,
) -> bool;

/// Collect intra-function `Cites` for standalone `InstChecker`.
#[kernel("Pcb.instCites")]
pub ghost fn inst_cites(w: &InstWitness) -> Cites;

/// Arity sanity check matching a Core function descriptor against `MachIface`.
#[kernel("Pcb.checkSpecMatchesIface")]
pub ghost fn check_spec_matches_iface<Wo: Oracle, X: Exts>(
    fd: &Fun<CoreD<Wo, X>>,
    fi: &MachIface,
) -> bool;

/// Program-level instantiation & inlining checker:
/// fuses `wf_prog(q)` with per-function `inst_check(&p.funs, &fa, &fb, &fi, &w, ifaces)`
/// across every function `(f, fa)` in `p` and interface `(f, fi)` in `ifaces`.
#[kernel("Pcb.inst_check_prog")]
pub ghost fn inst_check_prog<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    q: &Prog<CoreD<Wo, X>>,
    ifaces: &Tree<FunId, MachIface>,
    witnesses: &Tree<FunId, InstWitness>,
) -> bool;

/// Propositional boundary-matching and `NoTrap` citation hypotheses for `inst_sound`
/// (`Pcb.InstProgCerts` in `Inst.lean`).
#[kernel("Pcb.InstProgCerts")]
pub ghost fn inst_prog_certs<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    q: &Prog<CoreD<Wo, X>>,
    ifaces: &Tree<FunId, MachIface>,
    witnesses: &Tree<FunId, InstWitness>,
) -> Prop;

/// Standalone `Checker` packaging for pure monomorphization and dictionary `CallInd`
/// specialization (`inlined = Leaf`, zero cross-function inlining hypotheses).
#[kernel("Pcb.InstChecker")]
pub ghost struct InstChecker<Wo: Oracle, X: Exts>;

impl<Wo: Oracle, X: Exts> Checker<CoreD<Wo, X>, CoreD<Wo, X>> for InstChecker<Wo, X> {
    type W = InstWitness;

    #[kernel("Pcb.InstChecker")]
    fn sym_env() -> SymEnv;

    #[kernel("Pcb.InstChecker")]
    fn check_fun(
        fa: &Fun<CoreD<Wo, X>>,
        fb: &Fun<CoreD<Wo, X>>,
        fi: &MachIface,
        w: &InstWitness,
        callees: &Tree<FunId, MachIface>,
    ) -> bool;

    #[kernel("Pcb.InstChecker")]
    fn cites(w: &InstWitness) -> Cites;

    #[kernel("Pcb.InstChecker")]
    law sound_fun(
        fa: &Fun<CoreD<Wo, X>>,
        fb: &Fun<CoreD<Wo, X>>,
        fi: &MachIface,
        w: &InstWitness,
        callees: &Tree<FunId, MachIface>,
        n: Nat,
    );
}

/// Convenience law establishing `inst_prog_certs(p, q, ifaces, witnesses)` from its three
/// propositional obligations (`externs_eq`, `spec_match`, and `callee_facts_hold`).
#[kernel("Pcb.InstProgCerts.mk")]
pub law mk_inst_prog_certs<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    q: &Prog<CoreD<Wo, X>>,
    ifaces: &Tree<FunId, MachIface>,
    witnesses: &Tree<FunId, InstWitness>,
)
    requires p.externs == q.externs
    requires forall f: FunId, fi: MachIface {
        ifaces.get(f) == Option::Some(fi) ==> (
            (forall fa: Fun<CoreD<Wo, X>> {
                p.funs.get(f) == Option::Some(fa)
                    ==> CoreD::<Wo, X>::spec_matches_iface(&fa, &fi)
            }) &&
            (forall fb: Fun<CoreD<Wo, X>> {
                q.funs.get(f) == Option::Some(fb)
                    ==> CoreD::<Wo, X>::spec_matches_iface(&fb, &fi)
            })
        )
    }
    requires forall f: FunId, w: InstWitness, i: Nat {
        witnesses.get(f) == Option::Some(w) && i < w.callee_facts.len()
            ==> no_trap(p, w.callee_facts.index_at(i))
    }
    ensures inst_prog_certs(p, q, ifaces, witnesses);
