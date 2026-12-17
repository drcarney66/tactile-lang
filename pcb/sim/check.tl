//! Generic single-pass simulation checker `Sim<K>` and `sim_check_fun` (`pcb/sim/check.tl`).
//!
//! Ghost-only definitions bound 1-to-1 to `pcb/lean/Sim.lean` (`Pcb.checkSimBlock`,
//! `Pcb.walkBlocksTree`, `Pcb.sim_check_fun`, `Pcb.Sim`, `Pcb.Sim.sound_fun`).
//!
//! `sim_check_fun` walks `fb.blocks` once, consuming `w.walk` and `w.facts` sequentially in order,
//! bit-testing packed `RegionFacts` and store kill masks, verifying post-fixpoint `LiveSet` liveness,
//! and enforcing source and target cut-set acyclicity.

use crate::blk::syntax::{Block, Fun};
use crate::check::{Checker, Cites, DialectBoundary, MachIface};
use crate::dialect::FunId;
use crate::sim::rule::SymEnv;
use crate::sim::symcorr::SymCorr;
use crate::sim::witness::{FactUse, SimWitness, WalkEntry, sim_cites};
use crate::tree::Tree;
use lang::ghost_num::Nat;
use lang::option::Option;
use lang::seq::Seq;

/// Validates one target block `blk_b` at ID `b_tgt` against `fa`, consuming prefixes of `rem_walk`
/// and `rem_facts` sequentially (`Pcb.checkSimBlock`).
#[kernel("Pcb.checkSimBlock")]
pub ghost fn check_sim_block<A: DialectBoundary, B: DialectBoundary, K: SymCorr<A, B>>(
    fa: &Fun<A>,
    fb: &Fun<B>,
    fi: &MachIface,
    w: &SimWitness,
    callees: &Tree<FunId, MachIface>,
    b_tgt: Nat,
    blk_b: &Block<B>,
    rem_walk: Seq<WalkEntry>,
    rem_facts: Seq<FactUse>,
) -> Option<(Seq<WalkEntry>, Seq<FactUse>)>;

/// Walks the literal `Tree<Nat, Block<B>>` in-order without rebuilding it, threading remaining
/// `walk` and `facts` suffixes through every block (`Pcb.walkBlocksTree`).
#[kernel("Pcb.walkBlocksTree")]
pub ghost fn walk_blocks_tree<A: DialectBoundary, B: DialectBoundary, K: SymCorr<A, B>>(
    fa: &Fun<A>,
    fb: &Fun<B>,
    fi: &MachIface,
    w: &SimWitness,
    callees: &Tree<FunId, MachIface>,
    blocks: &Tree<Nat, Block<B>>,
    rem_walk: Seq<WalkEntry>,
    rem_facts: Seq<FactUse>,
) -> Option<(Seq<WalkEntry>, Seq<FactUse>)>;

/// **Single-Pass Generic Simulation Checker (`sim_check_fun`):**
/// Checks entry block arity and identity parameter map, cut-set acyclicity on both sides,
/// backward post-fixpoint liveness, and full single-pass block-tree walk consuming
/// `w.walk` and `w.facts` completely (`Pcb.sim_check_fun`).
#[kernel("Pcb.sim_check_fun")]
pub ghost fn sim_check_fun<A: DialectBoundary, B: DialectBoundary, K: SymCorr<A, B>>(
    fa: &Fun<A>,
    fb: &Fun<B>,
    fi: &MachIface,
    w: &SimWitness,
    callees: &Tree<FunId, MachIface>,
) -> bool;

/// The generic simulation checker instantiated by a dialect correspondence `K: SymCorr<A, B>`
/// (`Pcb.Sim`).
#[kernel("Pcb.Sim")]
pub ghost struct Sim<K>;

impl<A: DialectBoundary, B: DialectBoundary, K: SymCorr<A, B>> Checker<A, B> for Sim<K> {
    type W = SimWitness;

    open(pub) fn sym_env() -> SymEnv {
        K::sym_env()
    }

    open(pub) fn check_fun(
        fa: &Fun<A>,
        fb: &Fun<B>,
        fi: &MachIface,
        w: &SimWitness,
        callees: &Tree<FunId, MachIface>,
    ) -> bool {
        sim_check_fun::<A, B, K>(fa, fb, fi, w, callees)
    }

    open(pub) fn cites(w: &SimWitness) -> Cites {
        sim_cites(w)
    }

    #[kernel("Pcb.Sim.sound_fun")]
    law sound_fun(
        fa: &Fun<A>,
        fb: &Fun<B>,
        fi: &MachIface,
        w: &SimWitness,
        callees: &Tree<FunId, MachIface>,
        n: Nat,
    );
}
