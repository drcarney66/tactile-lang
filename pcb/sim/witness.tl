//! Simulation witness data structures (`pcb/sim/witness.tl`).
//!
//! Ghost-only definitions bound 1-to-1 to `pcb/lean/Sim.lean` (`Pcb.Placement`, `Pcb.Loc`,
//! `Pcb.HeadMap`, `Pcb.CallMap`, `Pcb.packPt`, `Pcb.FactUse`, `Pcb.RegionFacts`, `Pcb.LiveSet`,
//! `Pcb.WalkEntry`, `Pcb.SimWitness`, `Pcb.collectWalkRules`, `Pcb.simCites`).
//!
//! All data obeys the kernel data rules (`numNested == 0`, O(log N) literal `Tree` / `Radix`
//! lookup maps only per block or call, sequential `walk` / `facts` consumption, packed `Nat` bitsets,
//! proof-free `Pcb.SymCorrData` split and zero-`putDepth` lockstep blocks).

use crate::blk::syntax::Pt;
use crate::check::Cites;
use crate::radix::Radix;
use crate::sim::rule::{Rule, SymOp};
use crate::tree::Tree;
use lang::ghost_num::Nat;
use lang::option::Option;
use lang::seq::Seq;

/// Target storage placement of a value-numbered node (`Pcb.Placement`).
#[kernel("Pcb.Placement")]
pub ghost enum Placement {
    /// SSA / closed-block local slot index.
    Slot(Nat),
    /// Physical or virtual machine register index.
    Reg(Nat),
    /// Stack frame slot `(byte_offset, byte_size)`.
    Frame(Nat, Nat),
    /// Fat-pointer slice placement `(ptr_placement, len_placement)`.
    Slice(Nat, Nat),
    /// Linear token memory region bit index.
    Region(Nat),
    /// Ghost token erased at runtime.
    Erased,
}

impl Placement {
    /// Structural boolean equality on `Placement` (`Pcb.Placement.beq`).
    #[kernel("Pcb.Placement.beq")]
    pub fn beq(self, other: Placement) -> (eq: bool)
        ensures eq <==> (self == other);

    /// `a.beq(b) == true` implies `a == b` (`Pcb.Placement.eq_of_beq`).
    #[kernel("Pcb.Placement.eq_of_beq")]
    pub law eq_of_beq(a: Placement, b: Placement)
        requires a.beq(b) == true
        ensures a == b;
}

/// Location record for a value-numbered walk entry (`Pcb.Loc`, `CertErr`):
/// pairs the corresponding source symbolic DAG node ID in `src_blk` with its target `Placement`.
#[kernel("Pcb.Loc")]
pub ghost struct Loc {
    /// Source symbolic DAG node identifier within the corresponding source block.
    pub src_node: Nat,
    /// Target storage placement of this value.
    pub placement: Placement,
}

impl Loc {
    /// Structural boolean equality on `Loc` (`Pcb.Loc.beq`).
    #[kernel("Pcb.Loc.beq")]
    pub fn beq(self, other: Loc) -> (eq: bool)
        ensures eq <==> (self == other);

    /// `a.beq(b) == true` implies `a == b` (`Pcb.Loc.eq_of_beq`).
    #[kernel("Pcb.Loc.eq_of_beq")]
    pub law eq_of_beq(a: Loc, b: Loc)
        requires a.beq(b) == true
        ensures a == b;
}

/// Per-target-block mapping to its source head block and parameter source node IDs (`Pcb.HeadMap`).
#[kernel("Pcb.HeadMap")]
pub ghost struct HeadMap {
    /// Corresponding source block ID in `fa.blocks`.
    pub src_blk: Nat,
    /// Source parameter node IDs corresponding positionally to the target block's parameters.
    pub param_nodes: Seq<Nat>,
    /// Target storage placements of the target block's parameters.
    pub param_locs: Seq<Loc>,
    /// Whether this block belongs to the cycle-breaking cut set enforced for forward progress.
    pub is_cut: bool,
    /// Whether this block uses zero-`putDepth` lockstep block certification (`Pcb.HeadMap.lockstep`).
    pub lockstep: bool,
}

/// Target call point to source call point correspondence (`Pcb.CallMap`).
#[kernel("Pcb.CallMap")]
pub ghost struct CallMap {
    /// Program point `(blk, at)` of the call instruction in the target function.
    pub tgt_pt: Pt,
    /// Block ID of the corresponding source call instruction.
    pub src_blk: Nat,
    /// Instruction index of the corresponding source call instruction.
    pub src_at: Nat,
    /// Locations of the call arguments at the target call point.
    pub arg_locs: Seq<Loc>,
    /// Locations of the call return values after the target call point.
    pub ret_locs: Seq<Loc>,
    /// Packed `Nat` bitset of caller-preserved live registers/slots across the call.
    pub saved_set: Nat,
}

/// Packs a program point `(blk, at)` into a single `Nat` key `(blk << 32) + at` for `SimWitness.calls` (`Pcb.packPt`).
#[kernel("Pcb.packPt")]
pub ghost fn pack_pt(pt: Pt) -> Nat;

/// Cited safety fact in witness walk order (`Pcb.FactUse`):
/// identifies the target point, the source point whose runtime check is elided, and the numbered
/// `NoTrap` site ID in `fa.sites`.
#[kernel("Pcb.FactUse")]
pub ghost struct FactUse {
    /// Program point in the target function where the unchecked op sits.
    pub tgt_pt: Pt,
    /// Program point in the source function whose check is dropped.
    pub src_pt: Pt,
    /// Numbered site ID in `fa.sites` certified by `no_trap(p, NoTrap { fun, site })`.
    pub site: Nat,
}

/// Per-block packed token-region fact bitset and sequential store kill masks (`Pcb.RegionFacts`).
#[kernel("Pcb.RegionFacts")]
pub ghost struct RegionFacts {
    /// Packed `Nat` bitset of valid memory region facts at block entry.
    pub entry_mask: Nat,
    /// Packed `Nat` kill masks consumed sequentially by stores inside the block.
    pub store_kills: Seq<Nat>,
}

/// Per-block packed `Nat` liveness sets verified as a backward post-fixpoint (`Pcb.LiveSet`).
#[kernel("Pcb.LiveSet")]
pub ghost struct LiveSet {
    /// Packed `Nat` bitset of slots/registers live on block entry.
    pub live_in: Nat,
    /// Packed `Nat` bitset of slots/registers live on block exit.
    pub live_out: Nat,
    /// Optional per-instruction live-out bitsets in block order.
    pub inst_live_out: Seq<Nat>,
}

/// One value-numbered target instruction entry in `SimWitness.walk` (`Pcb.WalkEntry`).
#[kernel("Pcb.WalkEntry")]
pub ghost struct WalkEntry {
    /// Symbolic reading `SymOp` of the target instruction.
    pub op: SymOp,
    /// Source symbolic DAG node IDs of the instruction's operands.
    pub args: Seq<Nat>,
    /// Source node ID and target placement of the instruction's output.
    pub loc: Loc,
    /// Optional inline symbolic rewrite rule justified by `rule_valid`.
    pub rule: Option<Rule>,
}

/// Per-function simulation witness consumed by `sim_check_fun` (`Pcb.SimWitness`).
#[kernel("Pcb.SimWitness")]
pub ghost struct SimWitness {
    /// Per target block: its source head block, parameter node map, cut-set bit, and lockstep flag.
    pub heads: Tree<Nat, HeadMap>,
    /// Packed target call point `pack_pt(tgt_pt)` mapped to its source `CallMap`.
    pub calls: Tree<Nat, CallMap>,
    /// Target instruction entries in block-walk order, consumed sequentially by `sim_check_fun`.
    pub walk: Seq<WalkEntry>,
    /// Cited `FactUse` records in walk order for elided runtime checks.
    pub facts: Seq<FactUse>,
    /// Core->MIR per-block packed token-region facts and store kill masks.
    pub regions: Radix<RegionFacts>,
    /// Per-block packed liveness sets checked to be a backward post-fixpoint.
    pub live: Radix<LiveSet>,
}

/// Extracts all inline `Rule`s cited across a sequence of `WalkEntry` records (`Pcb.collectWalkRules`).
#[kernel("Pcb.collectWalkRules")]
pub ghost fn collect_walk_rules(walk: Seq<WalkEntry>) -> Seq<Rule>;

/// Builds the `Cites` summary (`facts = w.facts`, `rules = collect_walk_rules(w.walk)`) of `w: &SimWitness` (`Pcb.simCites`).
#[kernel("Pcb.simCites")]
pub ghost fn sim_cites(w: &SimWitness) -> (c: Cites)
    ensures c.facts == w.facts && c.rules == collect_walk_rules(w.walk);
