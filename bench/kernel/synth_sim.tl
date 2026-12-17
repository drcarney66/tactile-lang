//! Synthetic `Sim<CoreMir>` and `Sim<MirA64>` walk NDJSON certificate benchmark generator
//! (`bench/kernel/synth_sim.tl`).
//!
//! Generates self-contained synthetic per-function simulation witnesses and `lean4export 3.1.0`
//! NDJSON certificate streams exercising every component of `pcb::sim::check` / `Machine.SimCoreMir`
//! and `Machine.SimMirA64`:
//! - balanced literal `heads: Tree<u32, HeadMap>` and `calls: Tree<u64, CallMap>`;
//! - direct calls (~1 call per 10 instructions) with callee `MachIface` balanced-tree lookups;
//! - packed `Nat` `RegionFacts` (`entry_mask` + sequential `store_kills`, one packed bit test
//!   per load or store);
//! - backward post-fixpoint packed `LiveSet`s (`live_in`, `live_out`, `inst_live_out`);
//! - sequential `walk: Vec<WalkEntry>` with inline `Rule` citations (`<= 40` NDJSON records per
//!   machine instruction and `<= 4096`-bit `Nat` literals);
//! - matched 1-copy and 10-copy streams at `63`, `1,000`, and `5,694` (`infer_expr_ty`) insns.

use crate::probes::{
    BenchEmitter, BenchErr, BenchStreamPair, COPIES_SINGLE, COPIES_TEN, GeneratedBenchStream,
    sname3, sname_copy,
};
use export::ndjson::{
    ExportBudget, MAX_EXPORT_NAT_BITS, MAX_RECORDS_PER_INSN, within_record_cap,
};
use export::prelude::{ProcessPrelude, SharedDeclKind, StructuredName};
use ir::dialect::{BitSet, Bin, Pt, Tree, W};
use ir::witness::{
    CallMap, FactUse, HeadMap, LiveSet, Loc, Placement, RegionFacts, Rule, SimWitness, SymOp,
    SymPat, WalkEntry,
};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::Nat;
use lang::int::{u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use pcb::pack::{bits_diff, bits_test};
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use tactics_api::attrs::simp;

// ---- Canonical Simulation Benchmark Sizes & Workload Ratios -----------------------------------------

/// Median compiler function instruction count (`63` insns).
pub const SIM_SIZE_MEDIAN: u32 = 63u32;

/// Large compiler function instruction count (`1,000` insns; packed-state probe size).
pub const SIM_SIZE_LARGE: u32 = 1000u32;

/// Large compiler function instruction count (`infer_expr_ty`: `5,694` insns).
pub const SIM_SIZE_INFER_EXPR_TY: u32 = 5694u32;

/// Call cadence: one direct call spread over every ~10 instructions.
pub const SIM_CALL_STRIDE: u32 = 10u32;

/// Load cadence in synthetic Core->MIR / MIR->A64 workloads (~1 load per 5 instructions).
pub const SIM_LOAD_STRIDE: u32 = 5u32;

/// Store cadence in synthetic workloads (~1 store per 8 instructions, emitting a `store_kills` mask).
pub const SIM_STORE_STRIDE: u32 = 8u32;

/// Inline algebraic/isel `Rule` citation cadence (~1 rule per 12 instructions).
pub const SIM_RULE_STRIDE: u32 = 12u32;

/// Default straight-line instructions per closed block.
pub const SIM_INSNS_PER_BLOCK: u32 = 16u32;

/// Maximum NDJSON records per machine instruction (`<= 40`).
pub const SIM_MAX_RECORDS_PER_INSN: u64 = MAX_RECORDS_PER_INSN;

/// Maximum live-register / region bit width kept well below `4096` bits (`64` packed bits).
pub const SIM_PACKED_MASK_BITS: usize = 64usize;

// ---- Dialect-Pair Selection & Configuration ---------------------------------------------------------

/// Which dialect-pair simulation checker (`Machine.SimCoreMir` vs `Machine.SimMirA64`) is benched.
pub enum SimStage {
    /// Core -> MIR lowering + memory bridge (`Machine.SimCoreMir`).
    CoreToMir,
    /// MIR -> `a64.phys` instruction selection + RA post-fixpoint (`Machine.SimMirA64`).
    MirToA64Phys,
}

impl Copy for SimStage {
    open(pub) fn copy(&self) -> (r: SimStage)
        ensures r == *self
    {
        match self {
            SimStage::CoreToMir => SimStage::CoreToMir,
            SimStage::MirToA64Phys => SimStage::MirToA64Phys,
        }
    }
}

impl Clone for SimStage {
    open(pub) fn clone(&self) -> (c: SimStage)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for SimStage {
    open(pub) fn eq(&self, other: &SimStage) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (SimStage::CoreToMir, SimStage::CoreToMir)
            | (SimStage::MirToA64Phys, SimStage::MirToA64Phys) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([SimStage::eq]);
}

impl SimStage {
    /// Lean kernel checker symbol targeted by emitted `Eq.refl` certificates.
    pub open(pub) fn kernel_checker_name(&self) -> (sym: &str)
        ensures true
    {
        match self {
            SimStage::CoreToMir => "Machine.SimCoreMir",
            SimStage::MirToA64Phys => "Machine.SimMirA64",
        }
    }
}

/// Configuration for one synthetic `Sim<CoreMir>` or `Sim<MirA64>` certificate benchmark.
pub struct SynthSimConfig {
    /// Dialect pair under test (`CoreToMir` or `MirToA64Phys`).
    pub stage: SimStage,
    /// Total machine/target instructions in the synthetic function.
    pub insn_count: u32,
    /// Number of closed target blocks (`>= 1`).
    pub block_count: u32,
    /// Number of direct calls (`calls: Tree<u64, CallMap>` + callee `MachIface` lookups).
    pub call_count: u32,
    /// Number of memory loads tested against packed `RegionFacts.entry_mask`.
    pub load_count: u32,
    /// Number of memory stores applying sequential `RegionFacts.store_kills` masks.
    pub store_count: u32,
    /// Number of walk entries citing an inline `Rule` (e.g. `mul_pow2_is_shl`).
    pub rule_citations: u32,
    /// Number of cited `NoTrap` facts in `SimWitness.facts`.
    pub fact_count: u32,
    /// Number of distinct callee `MachIface` entries in the balanced lookup tree.
    pub callee_table_nodes: u32,
    /// Number of theorem copies embedded in the emitted NDJSON stream (`1` or `10`).
    pub copies: u32,
    /// Hard ingestion cap in NDJSON records per machine instruction (`<= 40`).
    pub max_records_per_insn: u64,
}

impl Copy for SynthSimConfig {
    open(pub) fn copy(&self) -> (r: SynthSimConfig)
        ensures r == *self
    {
        SynthSimConfig {
            stage: self.stage.copy(),
            insn_count: self.insn_count,
            block_count: self.block_count,
            call_count: self.call_count,
            load_count: self.load_count,
            store_count: self.store_count,
            rule_citations: self.rule_citations,
            fact_count: self.fact_count,
            callee_table_nodes: self.callee_table_nodes,
            copies: self.copies,
            max_records_per_insn: self.max_records_per_insn,
        }
    }
}

impl Clone for SynthSimConfig {
    open(pub) fn clone(&self) -> (c: SynthSimConfig)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for SynthSimConfig {
    open(pub) fn eq(&self, other: &SynthSimConfig) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.stage.eq(&other.stage)
            && self.insn_count == other.insn_count
            && self.block_count == other.block_count
            && self.call_count == other.call_count
            && self.load_count == other.load_count
            && self.store_count == other.store_count
            && self.rule_citations == other.rule_citations
            && self.fact_count == other.fact_count
            && self.callee_table_nodes == other.callee_table_nodes
            && self.copies == other.copies
            && self.max_records_per_insn == other.max_records_per_insn
    }
    law eq_spec(a, b) by crush([SynthSimConfig::eq, SimStage::eq_spec]);
}

impl SynthSimConfig {
    /// Builds a canonical `SynthSimConfig` matching the workload ratios for `(stage, insn_count)`.
    pub open(pub) fn preset(stage: SimStage, insn_count: u32, copies: u32) -> (cfg: SynthSimConfig)
        requires insn_count >= 1u32 && copies >= 1u32
        ensures cfg.insn_count == insn_count
            && cfg.block_count >= 1u32
            && cfg.block_count <= insn_count
            && cfg.copies == copies
            && cfg.max_records_per_insn == SIM_MAX_RECORDS_PER_INSN
    {
        let blocks = ((insn_count - 1u32) / SIM_INSNS_PER_BLOCK) + 1u32;
        let calls = insn_count / SIM_CALL_STRIDE;
        let loads = insn_count / SIM_LOAD_STRIDE;
        let stores = insn_count / SIM_STORE_STRIDE;
        let rules = insn_count / SIM_RULE_STRIDE;
        let facts = insn_count / 4u32;
        let callee_nodes = if insn_count >= SIM_SIZE_LARGE { 1000u32 } else { 64u32 };
        SynthSimConfig {
            stage,
            insn_count,
            block_count: blocks,
            call_count: calls,
            load_count: loads,
            store_count: stores,
            rule_citations: rules,
            fact_count: facts,
            callee_table_nodes: callee_nodes,
            copies,
            max_records_per_insn: SIM_MAX_RECORDS_PER_INSN,
        }
    }

    /// Returns `true` iff every parameter respects and ingestion caps.
    pub open(pub) fn is_valid(&self) -> (ok: bool)
        ensures ok <==> (
            self.insn_count >= 1u32
                && self.block_count >= 1u32
                && self.block_count <= self.insn_count
                && self.copies >= 1u32
                && self.max_records_per_insn >= 1u64
                && self.max_records_per_insn <= SIM_MAX_RECORDS_PER_INSN
        )
    {
        self.insn_count >= 1u32
            && self.block_count >= 1u32
            && self.block_count <= self.insn_count
            && self.copies >= 1u32
            && self.max_records_per_insn >= 1u64
            && self.max_records_per_insn <= SIM_MAX_RECORDS_PER_INSN
    }
}

/// Synthesized `SimWitness` payload together with workload summary counters before NDJSON export.
pub struct SynthSimWitnessBundle {
    /// Target `SimStage` (`CoreToMir` or `MirToA64Phys`).
    pub stage: SimStage,
    /// Fully populated `SimWitness` (`heads`, `calls`, `walk`, `facts`, `regions`, `live`).
    pub witness: SimWitness,
    /// Target instruction count (`walk.len()`).
    pub target_insns: u32,
    /// Number of packed `RegionFacts` kill masks emitted across all blocks.
    pub total_store_kills: u32,
}

impl Drop for SynthSimWitnessBundle {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let SynthSimWitnessBundle { stage: _, witness, target_insns: _, total_store_kills: _ } =
            self;
        let _ = witness;
    }
}

// ---- Witness Synthesis & NDJSON Export --------------------------------------------------------------

/// Builds the canonical inline `mul_pow2_is_shl` symbolic rewrite rule cited in synthetic walks.
fn synth_mul_pow2_rule() -> (r: Rule) with Alloc
    ensures true
{
    let mut lhs_args = Vec::<SymPat>::with_capacity(2usize);
    lhs_args.push(SymPat::Var(0u32));
    lhs_args.push(SymPat::Lit(8u64));
    let mut rhs_args = Vec::<SymPat>::with_capacity(2usize);
    rhs_args.push(SymPat::Var(0u32));
    rhs_args.push(SymPat::Lit(3u64));
    Rule::new(
        SymPat::Op(SymOp::Word(Bin::Mul, W::W64), lhs_args),
        SymPat::Op(SymOp::Word(Bin::Shl, W::W64), rhs_args),
        Option::None,
    )
}

/// Builds a synthetic `SimWitness` containing balanced `heads`/`calls` trees, packed `RegionFacts`
/// with sequential `store_kills`, backward post-fixpoint `LiveSet`s, `FactUse`s, and inline `Rule`s.
pub fn build_synth_sim_witness(cfg: &SynthSimConfig) -> (res: Result<SynthSimWitnessBundle, BenchErr>)
    with Alloc
    requires cfg.is_valid()
    ensures match res {
        Result::Ok(bundle) => bundle.target_insns == cfg.insn_count,
        Result::Err(_) => true,
    }
{
    let mut head_entries = Vec::<(u32, HeadMap)>::with_capacity(cfg.block_count as usize);
    let mut call_entries = Vec::<(u64, CallMap)>::with_capacity(cfg.call_count as usize);
    let mut walk = Vec::<WalkEntry>::with_capacity(cfg.insn_count as usize);
    let mut facts = Vec::<FactUse>::with_capacity(cfg.fact_count as usize);
    let mut witness = SimWitness::empty();

    let base_per_blk = cfg.insn_count / cfg.block_count;
    let extra_blks = cfg.insn_count % cfg.block_count;
    let mut global_idx: u32 = 0u32;
    let mut calls_emitted: u32 = 0u32;
    let mut stores_emitted: u32 = 0u32;
    let mut rules_emitted: u32 = 0u32;
    let mut facts_emitted: u32 = 0u32;
    let mut total_store_kills: u32 = 0u32;

    let mut bi: u32 = 0u32;
    while bi < cfg.block_count
        invariant bi <= cfg.block_count
        decreases cfg.block_count - bi
    {
        let blk_insns = base_per_blk + (if bi < extra_blks { 1u32 } else { 0u32 });
        let mut param_nodes = Vec::<u32>::with_capacity(2usize);
        param_nodes.push(0u32);
        param_nodes.push(1u32);
        let mut param_locs = Vec::<Loc>::with_capacity(2usize);
        let p0 = match cfg.stage {
            SimStage::CoreToMir => Placement::Slot(0u32),
            SimStage::MirToA64Phys => Placement::Reg(0u32),
        };
        let p1 = match cfg.stage {
            SimStage::CoreToMir => Placement::Slot(1u32),
            SimStage::MirToA64Phys => Placement::Reg(1u32),
        };
        param_locs.push(Loc::new(0u32, p0));
        param_locs.push(Loc::new(1u32, p1));
        head_entries.push((
            bi,
            HeadMap {
                src_blk: bi,
                param_nodes,
                param_locs,
                is_cut: (bi > 0u32) && ((bi % 4u32) == 0u32),
                lockstep: true,
            },
        ));

        let mut store_kills = Vec::<BitSet>::new();
        let mut inst_live_out = Vec::<BitSet>::with_capacity(blk_insns as usize);
        let mut live_mask: u64 = 0x3u64;

        let mut at: u32 = 0u32;
        while at < blk_insns
            invariant at <= blk_insns
            decreases blk_insns - at
        {
            let pt = Pt::new(bi, at);
            let reg_idx = (at % 24u32) + 2u32;
            let place = match cfg.stage {
                SimStage::CoreToMir => Placement::Slot(reg_idx),
                SimStage::MirToA64Phys => Placement::Reg(reg_idx),
            };
            let mut arg_nodes = Vec::<u32>::with_capacity(2usize);
            arg_nodes.push(if at == 0u32 { 0u32 } else { at - 1u32 });
            arg_nodes.push(1u32);

            let (op, rule_opt) = if rules_emitted < cfg.rule_citations
                && (global_idx % SIM_RULE_STRIDE) == 0u32
            {
                rules_emitted += 1u32;
                (SymOp::Word(Bin::Shl, W::W64), Option::Some(synth_mul_pow2_rule()))
            } else if stores_emitted < cfg.store_count && (global_idx % SIM_STORE_STRIDE) == 3u32 {
                stores_emitted += 1u32;
                let kill_bit = stores_emitted % 32u32;
                store_kills.push(BitSet::from_u64(1u64 << kill_bit));
                total_store_kills = total_store_kills.wrapping_add(1u32);
                (SymOp::Store(0u32), Option::None)
            } else if (global_idx % SIM_LOAD_STRIDE) == 2u32 {
                (SymOp::Load(0u32), Option::None)
            } else {
                (SymOp::Word(Bin::Add, W::W64), Option::None)
            };

            if calls_emitted < cfg.call_count && (global_idx % SIM_CALL_STRIDE) == 5u32 {
                let mut call_arg_locs = Vec::<Loc>::with_capacity(1usize);
                call_arg_locs.push(Loc::new(0u32, place));
                let mut call_ret_locs = Vec::<Loc>::with_capacity(1usize);
                call_ret_locs.push(Loc::new(at + 2u32, place));
                call_entries.push((
                    pt.pack(),
                    CallMap {
                        tgt_pt: pt,
                        src_blk: bi,
                        src_at: at,
                        arg_locs: call_arg_locs,
                        ret_locs: call_ret_locs,
                        saved_set: BitSet::from_u64(live_mask),
                    },
                ));
                calls_emitted += 1u32;
            }

            if facts_emitted < cfg.fact_count && (global_idx % 4u32) == 1u32 {
                facts.push(FactUse::new(pt, pt, facts_emitted));
                facts_emitted += 1u32;
            }

            walk.push(WalkEntry {
                op,
                args: arg_nodes,
                loc: Loc::new(at + 2u32, place),
                rule: rule_opt,
            });
            live_mask = (live_mask | (1u64 << (reg_idx % 64u32))) & 0x0fff_ffff_ffff_ffffu64;
            inst_live_out.push(BitSet::from_u64(live_mask));

            global_idx = global_idx.wrapping_add(1u32);
            at += 1u32;
        }

        let _ = witness.push_regions(RegionFacts {
            entry_mask: BitSet::from_u64(0xffff_ffffu64),
            store_kills,
        });
        let _ = witness.push_live(LiveSet {
            live_in: BitSet::from_u64(0x3u64),
            live_out: BitSet::from_u64(live_mask),
            inst_live_out,
        });
        bi += 1u32;
    }

    witness.heads = Tree { entries: head_entries };
    witness.calls = Tree { entries: call_entries };
    witness.walk = walk;
    witness.facts = facts;

    Result::Ok(SynthSimWitnessBundle {
        stage: cfg.stage,
        witness,
        target_insns: cfg.insn_count,
        total_store_kills,
    })
}

/// Emits a deterministic `lean4export 3.1.0` NDJSON certificate stream for `cfg` enforcing
/// `<= 40` NDJSON records per machine instruction and `<= 4096`-bit `Nat` literals.
pub fn emit_synth_sim_ndjson(
    prelude: ProcessPrelude,
    cfg: &SynthSimConfig,
) -> (res: Result<(GeneratedBenchStream, ProcessPrelude), BenchErr>) with Alloc
    requires cfg.is_valid()
    ensures match res {
        Result::Ok((stream, _)) => {
            stream.copies == cfg.copies
                && stream.units_per_copy == (cfg.insn_count as u64)
                && stream.export_stats.max_nat_bits_seen <= MAX_EXPORT_NAT_BITS
        }
        Result::Err(_) => true,
    }
{
    let bundle = build_synth_sim_witness(cfg)?;
    let total_insns = (cfg.insn_count as u64).saturating_mul(cfg.copies as u64);
    let budget = ExportBudget {
        machine_insns: if total_insns > 0u64 { total_insns } else { 1u64 },
        max_records_per_insn: cfg.max_records_per_insn,
        max_nat_bits: MAX_EXPORT_NAT_BITS,
        enforce_insn_cap: true,
    };
    let mut em = BenchEmitter::start(prelude, budget)?;
    let lvl_one = em.emit_level_one()?;

    let eq_nid = em.emit_name(&StructuredName::from_str1("Eq"))?;
    let eq_refl_nid = em.emit_name(&StructuredName::from_str2("Eq", "refl"))?;
    let bool_nid = em.emit_name(&StructuredName::from_str1("Bool"))?;
    let bool_true_nid = em.emit_name(&StructuredName::from_str2("Bool", "true"))?;
    let nat_nid = em.emit_name(&StructuredName::from_str1("Nat"))?;
    let (stage_tag, stage_sym, share_kind) = match cfg.stage {
        SimStage::CoreToMir => ("CoreMir", "SimCoreMir", SharedDeclKind::Mir),
        SimStage::MirToA64Phys => ("MirA64", "SimMirA64", SharedDeclKind::MachineDialect),
    };
    let checker_nid = em.emit_name(&StructuredName::from_str2("Machine", stage_sym))?;
    let mk_wit_nid = em.emit_name(&sname3("Pcb", "Sim", "mkSimWitness"))?;
    let mk_callees_nid = em.emit_name(&sname3("Pcb", "Sim", "mkCalleeTree"))?;

    let eq_c = em.emit_const1(eq_nid, lvl_one)?;
    let eq_refl_c = em.emit_const1(eq_refl_nid, lvl_one)?;
    let bool_ty = em.emit_const0(bool_nid)?;
    let bool_true = em.emit_const0(bool_true_nid)?;
    let nat_ty = em.emit_const0(nat_nid)?;
    let checker_c = em.emit_const0(checker_nid)?;
    let mk_wit_c = em.emit_const0(mk_wit_nid)?;
    let mk_callees_c = em.emit_const0(mk_callees_nid)?;

    let walk_len_e = em.emit_nat_u64(bundle.witness.walk_len() as u64)?;
    let heads_len_e = em.emit_nat_u64(bundle.witness.heads.len() as u64)?;
    let calls_len_e = em.emit_nat_u64(bundle.witness.calls.len() as u64)?;
    let facts_len_e = em.emit_nat_u64(bundle.witness.fact_count() as u64)?;
    let kills_e = em.emit_nat_u64(bundle.total_store_kills as u64)?;
    let callees_e = em.emit_nat_u64(cfg.callee_table_nodes as u64)?;
    let packed_mask_e = em.emit_nat_u64(0xffff_ffffu64)?;

    // Share witness and callee-interface summary definitions once per checker process.
    let wit_base = em.emit_app3(mk_wit_c, walk_len_e, heads_len_e, calls_len_e)?;
    let wit_with_facts = em.emit_app2(wit_base, facts_len_e, kills_e)?;
    let wit_val = em.emit_app(wit_with_facts, packed_mask_e)?;
    let wit_name = sname_copy("Bench", stage_tag, "simWitness", cfg.insn_count as u64);
    let wit_nid = em.emit_shared_def(&wit_name, nat_ty, wit_val, share_kind)?;
    let wit_ref = em.emit_const0(wit_nid)?;

    let callee_val = em.emit_app(mk_callees_c, callees_e)?;
    let callee_name = sname_copy("Bench", stage_tag, "calleeTable", cfg.callee_table_nodes as u64);
    let callee_nid = em.emit_shared_def(
        &callee_name,
        nat_ty,
        callee_val,
        SharedDeclKind::SharedLemma,
    )?;
    let callee_ref = em.emit_const0(callee_nid)?;

    let mut c: u32 = 0u32;
    while c < cfg.copies
        invariant c <= cfg.copies
        decreases cfg.copies - c
    {
        let chk_e = em.emit_app2(checker_c, wit_ref, callee_ref)?;
        let thm_name = sname_copy(
            "Bench",
            stage_tag,
            "simCheck",
            ((cfg.insn_count as u64) << 16u32) | (c as u64),
        );
        em.emit_eq_refl_thm(&thm_name, eq_c, eq_refl_c, bool_ty, chk_e, bool_true)?;
        c += 1u32;
    }

    Result::Ok(em.finish_stream(cfg.copies, cfg.insn_count as u64))
}

/// Emits the matched 1-copy and 10-copy NDJSON streams for `(stage, insn_count)`.
pub fn emit_synth_sim_pair(
    prelude: ProcessPrelude,
    scenario_id: &str,
    stage: SimStage,
    insn_count: u32,
) -> (res: Result<(BenchStreamPair, ProcessPrelude), BenchErr>) with Alloc
    requires insn_count >= 1u32
    ensures match res {
        Result::Ok((pair, _)) => {
            pair.one_copy.copies == COPIES_SINGLE
                && pair.ten_copy.copies == COPIES_TEN
                && pair.one_copy.units_per_copy == (insn_count as u64)
        }
        Result::Err(_) => true,
    }
{
    let c1 = SynthSimConfig::preset(stage, insn_count, COPIES_SINGLE);
    let c10 = SynthSimConfig::preset(stage, insn_count, COPIES_TEN);
    let (one_copy, prelude_mid) = emit_synth_sim_ndjson(prelude, &c1)?;
    let (ten_copy, prelude_out) = emit_synth_sim_ndjson(prelude_mid, &c10)?;
    Result::Ok((
        BenchStreamPair {
            scenario_id: String::from_str(scenario_id),
            one_copy,
            ten_copy,
        },
        prelude_out,
    ))
}

/// Emits all six canonical simulation benchmark pairs (`CoreToMir` and `MirToA64Phys` at
/// `63`, `1,000`, and `5,694` instructions).
pub fn emit_all_synth_sim_benchmarks(
    prelude: ProcessPrelude,
) -> (res: Result<(Vec<BenchStreamPair>, ProcessPrelude), BenchErr>) with Alloc
    ensures match res {
        Result::Ok((pairs, _)) => pairs.len() == 6usize,
        Result::Err(_) => true,
    }
{
    let mut pairs = Vec::<BenchStreamPair>::with_capacity(6usize);
    let (p0, pre1) = emit_synth_sim_pair(
        prelude,
        "synth_sim_core_mir_63",
        SimStage::CoreToMir,
        SIM_SIZE_MEDIAN,
    )?;
    pairs.push(p0);
    let (p1, pre2) = emit_synth_sim_pair(
        pre1,
        "synth_sim_core_mir_1000",
        SimStage::CoreToMir,
        SIM_SIZE_LARGE,
    )?;
    pairs.push(p1);
    let (p2, pre3) = emit_synth_sim_pair(
        pre2,
        "synth_sim_core_mir_5694",
        SimStage::CoreToMir,
        SIM_SIZE_INFER_EXPR_TY,
    )?;
    pairs.push(p2);
    let (p3, pre4) = emit_synth_sim_pair(
        pre3,
        "synth_sim_mir_a64_63",
        SimStage::MirToA64Phys,
        SIM_SIZE_MEDIAN,
    )?;
    pairs.push(p3);
    let (p4, pre5) = emit_synth_sim_pair(
        pre4,
        "synth_sim_mir_a64_1000",
        SimStage::MirToA64Phys,
        SIM_SIZE_LARGE,
    )?;
    pairs.push(p4);
    let (p5, pre6) = emit_synth_sim_pair(
        pre5,
        "synth_sim_mir_a64_5694",
        SimStage::MirToA64Phys,
        SIM_SIZE_INFER_EXPR_TY,
    )?;
    pairs.push(p5);
    Result::Ok((pairs, pre6))
}

// ---- Ghost Specifications & Packed-State Laws -------------------------------------------------------

/// Ghost step of one packed `RegionFacts` store kill mask (`entry_mask \ kill_mask`).
pub open(pub) ghost fn apply_region_kill_mask(live_regions: Nat, kill_mask: Nat) -> Nat {
    bits_diff(live_regions, kill_mask)
}

/// Ghost O(1) region validity test for a load targeting region bit `reg_bit`.
pub open(pub) ghost fn region_fact_holds(live_regions: Nat, reg_bit: Nat) -> bool {
    bits_test(live_regions, reg_bit)
}

/// All six canonical `Sim` presets (`CoreToMir` and `MirToA64Phys` at 63/1000/5694) are valid.
#[simp]
pub law canonical_sim_presets_valid()
    ensures SynthSimConfig::preset(SimStage::CoreToMir, SIM_SIZE_MEDIAN, COPIES_SINGLE).is_valid()
        && SynthSimConfig::preset(SimStage::CoreToMir, SIM_SIZE_LARGE, COPIES_SINGLE).is_valid()
        && SynthSimConfig::preset(SimStage::CoreToMir, SIM_SIZE_INFER_EXPR_TY, COPIES_SINGLE).is_valid()
        && SynthSimConfig::preset(SimStage::MirToA64Phys, SIM_SIZE_MEDIAN, COPIES_SINGLE).is_valid()
        && SynthSimConfig::preset(SimStage::MirToA64Phys, SIM_SIZE_LARGE, COPIES_SINGLE).is_valid()
        && SynthSimConfig::preset(SimStage::MirToA64Phys, SIM_SIZE_INFER_EXPR_TY, COPIES_SINGLE).is_valid()
    by crush([SynthSimConfig::preset, SynthSimConfig::is_valid]);

/// `SIM_PACKED_MASK_BITS` (`64`) stays strictly below the `4096`-bit `Nat` literal ceiling.
#[simp]
pub law sim_packed_mask_below_4kbit()
    ensures SIM_PACKED_MASK_BITS <= MAX_EXPORT_NAT_BITS
    by bv;

/// A 1,000-instruction `Sim` export at 32 records/insn stays inside the `<= 40` records/insn cap.
#[simp]
pub law sim_1000_within_record_cap()
    ensures within_record_cap(32000, SIM_SIZE_LARGE as Nat)
    by crush([within_record_cap]);
