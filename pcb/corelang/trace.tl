//! Core chronological world trace and `Oracle` world-answer trait (`pcb/corelang/trace.tl`).
//!
//! Ghost-only definitions bound 1-to-1 to `pcb/lean/Blk.lean` (`Pcb.TraceEvent`, `Pcb.CoreTrace`,
//! `Pcb.Oracle`) and `pcb/lean/Wf.lean` (`Pcb.poolOf`, `Pcb.Oracle.keeps`, `Pcb.Oracle.keepsExt`).
//! Renamed `Oracle` (from `World`) so `World` names exclusively `lang`'s effect.

use crate::blk::syntax::{ExternId, ExternSig};
use crate::corelang::val::{Val, Vals};
use crate::tree::Tree;
use lang::ghost_num::{Nat, Prop};
use lang::seq::Seq;

/// Single external world interaction `(ext, args, answer)` recorded in `CoreTrace` (`Pcb.TraceEvent`).
#[kernel("Pcb.TraceEvent")]
pub ghost struct TraceEvent {
    /// Foreign or syscall extern identifier invoked at this interaction.
    pub ext: ExternId,
    /// Arguments passed to `ext` (packed in unnested `Vals`).
    pub args: Vals,
    /// Values returned by the world oracle for this call (packed in unnested `Vals`).
    pub answer: Vals,
}

impl TraceEvent {
    /// Constructs a `TraceEvent` from `Seq<Val>` argument and answer vectors.
    pub open(pub) fn from_seqs(ext: ExternId, args: Seq<Val>, answer: Seq<Val>) -> (ev: TraceEvent)
        ensures ev.ext == ext && ev.args == Vals::of_seq(args) && ev.answer == Vals::of_seq(answer)
    {
        TraceEvent {
            ext,
            args: Vals::of_seq(args),
            answer: Vals::of_seq(answer),
        }
    }
}

/// Core's dialect state: the chronological world interaction trace (`abbrev CoreTrace := List TraceEvent`).
/// Core carries no ambient heap; raw memory lives strictly inside linear `Tok` values.
pub ghost type CoreTrace = Seq<TraceEvent>;

/// World oracle trait parameterizing `CoreD<Wo, X>` (`Pcb.Oracle`).
/// Renamed `Oracle` so `World` names only `lang::world::World`.
#[kernel("Pcb.Oracle")]
pub ghost trait Oracle {
    /// Deterministically answers extern call `ext(args)` given prior world trace `trace`.
    fn answer(trace: CoreTrace, ext: ExternId, args: Seq<Val>) -> Seq<Val>;
}

/// Cumulative address pool allocated up to trace `tr`: `init_pool` unioned with all earlier extern answers (`Pcb.poolOf`).
#[kernel("Pcb.poolOf")]
pub ghost fn pool_of(init_pool: ghost fn(Nat) -> Prop, tr: CoreTrace, addr: Nat) -> Prop;

/// Asserts that world oracle `Wo` respects `externs` relative to initial reserved address pool `init_pool`
/// (`Pcb.Oracle.keeps`): non-token externs return token-free values, and
/// `FreshTok`-contracted token externs mint pairwise-disjoint tokens disjoint from `pool_of(init_pool, tr, ..)`.
#[kernel("Pcb.Oracle.keeps")]
pub ghost fn oracle_keeps<Wo: Oracle>(
    externs: Tree<ExternId, ExternSig>,
    init_pool: ghost fn(Nat) -> Prop,
) -> Prop;

/// Universal oracle contract satisfaction across every initial reserved pool (`Pcb.Oracle.keepsExt`, `w.keeps(ext)`).
#[kernel("Pcb.Oracle.keepsExt")]
pub ghost fn oracle_keeps_ext<Wo: Oracle>(externs: Tree<ExternId, ExternSig>) -> Prop;
