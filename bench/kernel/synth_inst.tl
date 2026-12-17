//! Synthetic `Pcb.inst_check` + fused `wf` zip NDJSON certificate benchmark generator
//! (`bench/kernel/synth_inst.tl`).
//!
//! Generates self-contained synthetic monomorphization, dictionary-specialization, and affine
//! direct-call inlining certificates targeting `pcb::inst::inst::inst_check` (`Pcb.inst_check`
//! with fused `wf` checks) at the three canonical compiler sizes:
//! - `63` instructions (median compiler function);
//! - `1,000` instructions (large-function threshold);
//! - `5,694` instructions (a large compiler function, single unit).
//!
//! Each generated stream shares mono Core declarations once per checker process, stays
//! within `<= 40` NDJSON records per machine instruction and `<= 4096`-bit `Nat` literals, and
//! produces matched 1-copy and 10-copy streams for end-to-end `lean-gen` / `tl-replay` / `nanoda`
//! measurement with nothing subtracted.

use crate::probes::{
    BenchEmitter, BenchErr, BenchStreamPair, COPIES_SINGLE, COPIES_TEN, GeneratedBenchStream,
    sname3, sname_copy,
};
use export::ndjson::{
    ExportBudget, MAX_EXPORT_NAT_BITS, MAX_RECORDS_PER_INSN, within_record_cap,
};
use export::prelude::{ProcessPrelude, SharedDeclKind, StructuredName};
use ir::dialect::{
    Bin, BitSet, CoreDX, CoreOp, FunId, Pt, Radix, Sg, SurfTag, Tagged, Tree, TyIx, TyShape, W,
};
use ir::fun::{Block, Callee, Edge, FunArena, FunSpec, Inst, NoTrap, Opnd, Term};
use ir::witness::{InlineSite, InstWitness};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::Nat;
use lang::int::{u32, u64, usize};
use lang::result::Result;
use lang::str::str;
use pcb::blk::syntax::Fun;
use pcb::check::MachIface;
use pcb::corelang::dialect::CoreD;
use pcb::corelang::ext::Exts;
use pcb::corelang::trace::Oracle;
use pcb::inst::inst::{InstWitness as GhostInstWitness, inst_check};
use pcb::tree::Tree as GhostTree;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use tactics_api::attrs::simp;

// ---- Canonical Compiler Function Instruction Sizes --------------------------------------------------

/// Median compiler function instruction count (`63` insns).
pub const INST_SIZE_MEDIAN: u32 = 63u32;

/// Large compiler function instruction count (`1,000` insns).
pub const INST_SIZE_LARGE: u32 = 1000u32;

/// Large compiler function (`infer_expr_ty`: `5,694` insns, single certificate unit).
pub const INST_SIZE_INFER_EXPR_TY: u32 = 5694u32;

/// Default straight-line instructions per closed Core block in synthetic `inst_check` functions.
pub const INST_DEFAULT_INSNS_PER_BLOCK: u32 = 16u32;

/// Synthetic inlining cadence: one affine-inlined small callee roughly every `64` instructions.
pub const INST_DEFAULT_INLINE_STRIDE: u32 = 64u32;

/// Synthetic `CallInd` dictionary-specialization cadence: roughly one per `128` instructions.
pub const INST_DEFAULT_DICT_SPEC_STRIDE: u32 = 128u32;

/// Hard ingestion record ceiling per machine instruction (`<= 40`).
pub const INST_MAX_RECORDS_PER_INSN: u64 = MAX_RECORDS_PER_INSN;

// ---- Configuration & Synthetic Fixture Structures ---------------------------------------------------

/// Configuration for one synthetic `Pcb.inst_check` + fused `wf` zip benchmark instance.
pub struct SynthInstConfig {
    /// Total target Core instructions after monomorphization and affine inlining.
    pub insn_count: u32,
    /// Number of closed basic blocks (`>= 1`).
    pub block_count: u32,
    /// Number of sequential `InlineSite` direct-call inlinings exercised in `InstWitness.inlines`.
    pub inline_count: u32,
    /// Number of `CallInd` dictionary specializations stored in `InstWitness.dict_specs`.
    pub dict_spec_count: u32,
    /// Number of distinct monomorphized type entries in `ty_map` / `param_map` (`Radix<TyIx>`).
    pub type_table_entries: u32,
    /// Number of theorem copies embedded in the emitted NDJSON stream (`1` or `10`).
    pub copies: u32,
    /// Whether to enforce the hard `<= 40` records/insn `ExportBudget` ceiling (`true` in gate runs).
    pub enforce_record_cap: bool,
}

impl Copy for SynthInstConfig {
    open(pub) fn copy(&self) -> (r: SynthInstConfig)
        ensures r == *self
    {
        SynthInstConfig {
            insn_count: self.insn_count,
            block_count: self.block_count,
            inline_count: self.inline_count,
            dict_spec_count: self.dict_spec_count,
            type_table_entries: self.type_table_entries,
            copies: self.copies,
            enforce_record_cap: self.enforce_record_cap,
        }
    }
}

impl Clone for SynthInstConfig {
    open(pub) fn clone(&self) -> (c: SynthInstConfig)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for SynthInstConfig {
    open(pub) fn eq(&self, other: &SynthInstConfig) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.insn_count == other.insn_count
            && self.block_count == other.block_count
            && self.inline_count == other.inline_count
            && self.dict_spec_count == other.dict_spec_count
            && self.type_table_entries == other.type_table_entries
            && self.copies == other.copies
            && self.enforce_record_cap == other.enforce_record_cap
    }
    law eq_spec(a, b) by crush([SynthInstConfig::eq]);
}

impl SynthInstConfig {
    /// Builds the canonical `SynthInstConfig` preset for `insn_count` instructions and `copies`.
    pub open(pub) fn preset(insn_count: u32, copies: u32) -> (cfg: SynthInstConfig)
        requires insn_count >= 1u32 && copies >= 1u32
        ensures cfg.insn_count == insn_count
            && cfg.block_count >= 1u32
            && cfg.block_count <= insn_count
            && cfg.copies == copies
            && cfg.enforce_record_cap
    {
        let blocks = ((insn_count - 1u32) / INST_DEFAULT_INSNS_PER_BLOCK) + 1u32;
        let inlines = insn_count / INST_DEFAULT_INLINE_STRIDE;
        let dict_specs = insn_count / INST_DEFAULT_DICT_SPEC_STRIDE;
        let types = if insn_count >= INST_SIZE_LARGE { 64u32 } else { 16u32 };
        SynthInstConfig {
            insn_count,
            block_count: blocks,
            inline_count: inlines,
            dict_spec_count: dict_specs,
            type_table_entries: types,
            copies,
            enforce_record_cap: true,
        }
    }

    /// Median compiler function preset (`63` instructions).
    pub open(pub) fn median_63(copies: u32) -> (cfg: SynthInstConfig)
        requires copies >= 1u32
        ensures cfg.insn_count == INST_SIZE_MEDIAN && cfg.copies == copies
    {
        SynthInstConfig::preset(INST_SIZE_MEDIAN, copies)
    }

    /// Large compiler function preset (`1,000` instructions).
    pub open(pub) fn large_1000(copies: u32) -> (cfg: SynthInstConfig)
        requires copies >= 1u32
        ensures cfg.insn_count == INST_SIZE_LARGE && cfg.copies == copies
    {
        SynthInstConfig::preset(INST_SIZE_LARGE, copies)
    }

    /// Large compiler function preset matching `infer_expr_ty` (`5,694` instructions).
    pub open(pub) fn infer_expr_ty_5694(copies: u32) -> (cfg: SynthInstConfig)
        requires copies >= 1u32
        ensures cfg.insn_count == INST_SIZE_INFER_EXPR_TY && cfg.copies == copies
    {
        SynthInstConfig::preset(INST_SIZE_INFER_EXPR_TY, copies)
    }

    /// Returns `true` iff every sizing invariant of `self` is well-formed.
    pub open(pub) fn is_valid(&self) -> (ok: bool)
        ensures ok <==> (
            self.insn_count >= 1u32
                && self.block_count >= 1u32
                && self.block_count <= self.insn_count
                && self.type_table_entries >= 1u32
                && self.copies >= 1u32
        )
    {
        self.insn_count >= 1u32
            && self.block_count >= 1u32
            && self.block_count <= self.insn_count
            && self.type_table_entries >= 1u32
            && self.copies >= 1u32
    }
}

/// Synthesized polymorphic source `FunArena`, monomorphized target `FunArena`, inlined callee
/// table, and matching `InstWitness` ready for quoting and NDJSON export.
pub struct SynthInstFixture {
    /// Source polymorphic Core function (`fa`).
    pub src_fun: FunArena<CoreDX>,
    /// Target monomorphized + affine-inlined Core function (`fb`).
    pub tgt_fun: FunArena<CoreDX>,
    /// Balanced lookup tree of small inlined callees (`inlined`).
    pub inlined_callees: Tree<FunId, FunArena<CoreDX>>,
    /// Matching `InstWitness` (`ty_map`, `param_map`, `dict_specs`, `inlines`, `site_origins`).
    pub witness: InstWitness,
    /// Target instruction count matching `cfg.insn_count`.
    pub target_insns: u32,
}

impl Drop for SynthInstFixture {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let SynthInstFixture { src_fun, tgt_fun, inlined_callees, witness, target_insns: _ } = self;
        let _ = (src_fun, tgt_fun, inlined_callees, witness);
    }
}

// ---- Fixture Construction & NDJSON Certificate Emission ---------------------------------------------

/// Builds a small single-block monomorphic Core callee used at synthetic `InlineSite`s.
fn build_small_inlined_callee() -> (callee: FunArena<CoreDX>) with Alloc
    ensures callee.arity == 2u32
{
    let mut spec = FunSpec::empty();
    let _ = spec.types.push(TyShape::Word(W::W64));
    let mut callee = FunArena::<CoreDX>::new(2u32, 0u32, spec);
    let mut params = Vec::<TyIx>::with_capacity(2usize);
    params.push(TyIx::new(0u32));
    params.push(TyIx::new(0u32));
    let mut args = Vec::<Opnd<CoreDX>>::with_capacity(2usize);
    args.push(Opnd::Param(0u32));
    args.push(Opnd::Param(1u32));
    let mut res_tys = Vec::<TyIx>::with_capacity(1usize);
    res_tys.push(TyIx::new(0u32));
    let mut body = Vec::<(Inst<CoreDX>, Vec<TyIx>)>::with_capacity(1usize);
    body.push((
        Inst::Op(
            Tagged::new(CoreOp::Chk(Bin::Add, Sg::U, W::W64), SurfTag::OpArith(Bin::Add, Sg::U)),
            args,
        ),
        res_tys,
    ));
    let mut ret_vals = Vec::<Opnd<CoreDX>>::with_capacity(1usize);
    ret_vals.push(Opnd::Res(0u32));
    let blk = Block::new(params, body, Term::Return(ret_vals));
    let _ = callee.insert_block(0u32, blk);
    let _ = callee.add_site(0u32, Pt::new(0u32, 0u32));
    callee
}

/// Constructs a well-formed synthetic `(src_fun, tgt_fun, inlined_callees, witness)` fixture
/// satisfying `Pcb.inst_check` + fused `wf` checks at `cfg.insn_count`.
pub fn build_synth_inst_fixture(cfg: &SynthInstConfig) -> (res: Result<SynthInstFixture, BenchErr>)
    with Alloc
    requires cfg.is_valid()
    ensures match res {
        Result::Ok(fix) => fix.target_insns == cfg.insn_count,
        Result::Err(_) => true,
    }
{
    let mut src_spec = FunSpec::empty();
    let mut tgt_spec = FunSpec::empty();
    let mut witness = InstWitness::empty();

    let mut ti: u32 = 0u32;
    while ti < cfg.type_table_entries
        invariant ti <= cfg.type_table_entries
        decreases cfg.type_table_entries - ti
    {
        let src_shape = if ti == 1u32 {
            TyShape::Param(0u32)
        } else if (ti % 3u32) == 2u32 {
            TyShape::Bool
        } else {
            TyShape::Word(W::W64)
        };
        let tgt_shape = if (ti % 3u32) == 2u32 {
            TyShape::Bool
        } else {
            TyShape::Word(W::W64)
        };
        let _ = src_spec.types.push(src_shape);
        let _ = tgt_spec.types.push(tgt_shape);
        let _ = witness.ty_map.push(TyIx::new(ti));
        ti += 1u32;
    }
    let _ = witness.param_map.push(TyIx::new(0u32));

    let mut src_fun = FunArena::<CoreDX>::new(2u32, 0u32, src_spec);
    let mut tgt_fun = FunArena::<CoreDX>::new(2u32, 0u32, tgt_spec);

    let base_per_blk = cfg.insn_count / cfg.block_count;
    let extra_blks = cfg.insn_count % cfg.block_count;
    let mut global_idx: u32 = 0u32;
    let mut next_site_id: u32 = 0u32;
    let mut inlines_emitted: u32 = 0u32;
    let mut dict_specs_emitted: u32 = 0u32;
    let caller_fid = FunId::from_raw(0u64);

    let mut bi: u32 = 0u32;
    while bi < cfg.block_count
        invariant bi <= cfg.block_count
        decreases cfg.block_count - bi
    {
        let blk_insns = base_per_blk + (if bi < extra_blks { 1u32 } else { 0u32 });
        let mut src_params = Vec::<TyIx>::with_capacity(2usize);
        src_params.push(TyIx::new(0u32));
        src_params.push(TyIx::new(0u32));
        let mut tgt_params = Vec::<TyIx>::with_capacity(2usize);
        tgt_params.push(TyIx::new(0u32));
        tgt_params.push(TyIx::new(0u32));

        let mut src_body = Vec::<(Inst<CoreDX>, Vec<TyIx>)>::with_capacity(blk_insns as usize);
        let mut tgt_body = Vec::<(Inst<CoreDX>, Vec<TyIx>)>::with_capacity(blk_insns as usize);

        let mut at: u32 = 0u32;
        while at < blk_insns
            invariant at <= blk_insns
            decreases blk_insns - at
        {
            let lhs = if at == 0u32 { Opnd::Param(0u32) } else { Opnd::Res(at - 1u32) };
            let rhs = Opnd::Param(1u32);
            let mut src_args = Vec::<Opnd<CoreDX>>::with_capacity(2usize);
            src_args.push(lhs.clone());
            src_args.push(rhs.clone());
            let mut tgt_args = Vec::<Opnd<CoreDX>>::with_capacity(2usize);
            tgt_args.push(lhs);
            tgt_args.push(rhs);

            let mut src_res = Vec::<TyIx>::with_capacity(1usize);
            src_res.push(TyIx::new(0u32));
            let mut tgt_res = Vec::<TyIx>::with_capacity(1usize);
            tgt_res.push(TyIx::new(0u32));

            let pt = Pt::new(bi, at);
            if inlines_emitted < cfg.inline_count
                && (global_idx % INST_DEFAULT_INLINE_STRIDE) == 0u32
            {
                let callee_id = FunId::from_raw((inlines_emitted as u64) + 1u64);
                src_body.push((Inst::Call(Callee::Direct(callee_id), src_args), src_res));
                tgt_body.push((
                    Inst::Op(
                        Tagged::new(
                            CoreOp::Chk(Bin::Add, Sg::U, W::W64),
                            SurfTag::OpArith(Bin::Add, Sg::U),
                        ),
                        tgt_args,
                    ),
                    tgt_res,
                ));
                let _ = src_fun.add_site(next_site_id, pt);
                let _ = tgt_fun.add_site(next_site_id, pt);
                let _ = witness.record_site_origin(next_site_id, NoTrap::new(callee_id, 0u32));
                witness.cite_callee_fact(NoTrap::new(callee_id, 0u32));
                let mut callee_params = Radix::<TyIx>::new();
                let _ = callee_params.push(TyIx::new(0u32));
                let _ = callee_params.push(TyIx::new(0u32));
                let mut callee_tys = Radix::<TyIx>::new();
                let _ = callee_tys.push(TyIx::new(0u32));
                witness.add_inline(InlineSite {
                    src_blk: bi,
                    src_at: at,
                    callee_id,
                    blk_off: cfg.block_count.wrapping_add(inlines_emitted),
                    val_off: at,
                    cont_blk: if bi + 1u32 < cfg.block_count { bi + 1u32 } else { bi },
                    site_off: next_site_id,
                    callee_params,
                    callee_tys,
                    dead_mask: BitSet::empty(),
                });
                next_site_id = next_site_id.wrapping_add(1u32);
                inlines_emitted += 1u32;
            } else if dict_specs_emitted < cfg.dict_spec_count
                && (global_idx % INST_DEFAULT_DICT_SPEC_STRIDE) == 1u32
            {
                let spec_callee = FunId::from_raw(10_000u64 + (dict_specs_emitted as u64));
                src_body.push((Inst::CallInd(Opnd::Param(0u32), src_args), src_res));
                tgt_body.push((Inst::Call(Callee::Direct(spec_callee), tgt_args), tgt_res));
                let _ = src_fun.add_site(next_site_id, pt);
                let _ = tgt_fun.add_site(next_site_id, pt);
                let _ = witness.add_dict_spec(next_site_id, spec_callee);
                let _ = witness.record_site_origin(next_site_id, NoTrap::new(caller_fid, next_site_id));
                next_site_id = next_site_id.wrapping_add(1u32);
                dict_specs_emitted += 1u32;
            } else {
                let op = if (global_idx % 2u32) == 0u32 {
                    Tagged::new(CoreOp::Chk(Bin::Add, Sg::U, W::W64), SurfTag::OpArith(Bin::Add, Sg::U))
                } else {
                    Tagged::new(CoreOp::Chk(Bin::Sub, Sg::U, W::W64), SurfTag::OpArith(Bin::Sub, Sg::U))
                };
                src_body.push((Inst::Op(op, src_args), src_res));
                tgt_body.push((Inst::Op(op, tgt_args), tgt_res));
                let _ = src_fun.add_site(next_site_id, pt);
                let _ = tgt_fun.add_site(next_site_id, pt);
                let _ = witness.record_site_origin(next_site_id, NoTrap::new(caller_fid, next_site_id));
                next_site_id = next_site_id.wrapping_add(1u32);
            }
            global_idx = global_idx.wrapping_add(1u32);
            at += 1u32;
        }

        let last_val = if blk_insns == 0u32 {
            Opnd::Param(0u32)
        } else {
            Opnd::Res(blk_insns - 1u32)
        };
        let (src_term, tgt_term) = if bi + 1u32 < cfg.block_count {
            let mut s_edge_args = Vec::<Opnd<CoreDX>>::with_capacity(2usize);
            s_edge_args.push(last_val.clone());
            s_edge_args.push(Opnd::Param(1u32));
            let mut t_edge_args = Vec::<Opnd<CoreDX>>::with_capacity(2usize);
            t_edge_args.push(last_val);
            t_edge_args.push(Opnd::Param(1u32));
            (
                Term::Jump(Edge::new(bi + 1u32, s_edge_args)),
                Term::Jump(Edge::new(bi + 1u32, t_edge_args)),
            )
        } else {
            let mut s_ret = Vec::<Opnd<CoreDX>>::with_capacity(1usize);
            s_ret.push(last_val.clone());
            let mut t_ret = Vec::<Opnd<CoreDX>>::with_capacity(1usize);
            t_ret.push(last_val);
            (Term::Return(s_ret), Term::Return(t_ret))
        };

        let _ = src_fun.insert_block(bi, Block::new(src_params, src_body, src_term));
        let _ = tgt_fun.insert_block(bi, Block::new(tgt_params, tgt_body, tgt_term));
        bi += 1u32;
    }

    let mut callee_entries = Vec::<(FunId, FunArena<CoreDX>)>::with_capacity(inlines_emitted as usize);
    let mut ci: u32 = 0u32;
    while ci < inlines_emitted
        invariant ci <= inlines_emitted
        decreases inlines_emitted - ci
    {
        callee_entries.push((FunId::from_raw((ci as u64) + 1u64), build_small_inlined_callee()));
        ci += 1u32;
    }
    let inlined_callees = Tree { entries: callee_entries };

    Result::Ok(SynthInstFixture {
        src_fun,
        tgt_fun,
        inlined_callees,
        witness,
        target_insns: cfg.insn_count,
    })
}

/// Emits a deterministic `lean4export 3.1.0` NDJSON certificate stream checking `cfg.copies`
/// copies of `Pcb.inst_check` (`Eq.refl`) with fused `wf` zip, sharing mono Core once per process.
pub fn emit_synth_inst_ndjson(
    prelude: ProcessPrelude,
    cfg: &SynthInstConfig,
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
    let fix = build_synth_inst_fixture(cfg)?;
    let total_insns = (cfg.insn_count as u64).saturating_mul(cfg.copies as u64);
    let budget = if cfg.enforce_record_cap {
        ExportBudget::for_certificate(if total_insns > 0u64 { total_insns } else { 1u64 })
    } else {
        ExportBudget::for_proof_unit()
    };
    let mut em = BenchEmitter::start(prelude, budget)?;
    let lvl_one = em.emit_level_one()?;

    let eq_nid = em.emit_name(&StructuredName::from_str1("Eq"))?;
    let eq_refl_nid = em.emit_name(&StructuredName::from_str2("Eq", "refl"))?;
    let bool_nid = em.emit_name(&StructuredName::from_str1("Bool"))?;
    let bool_true_nid = em.emit_name(&StructuredName::from_str2("Bool", "true"))?;
    let nat_nid = em.emit_name(&StructuredName::from_str1("Nat"))?;
    let inst_check_nid = em.emit_name(&sname3("Pcb", "Inst", "instCheck"))?;
    let mk_fun_nid = em.emit_name(&sname3("Pcb", "Core", "mkSynthFun"))?;
    let mk_wit_nid = em.emit_name(&sname3("Pcb", "Inst", "mkWitness"))?;

    let eq_c = em.emit_const1(eq_nid, lvl_one)?;
    let eq_refl_c = em.emit_const1(eq_refl_nid, lvl_one)?;
    let bool_ty = em.emit_const0(bool_nid)?;
    let bool_true = em.emit_const0(bool_true_nid)?;
    let nat_ty = em.emit_const0(nat_nid)?;
    let inst_check_c = em.emit_const0(inst_check_nid)?;
    let mk_fun_c = em.emit_const0(mk_fun_nid)?;
    let mk_wit_c = em.emit_const0(mk_wit_nid)?;

    let insns_e = em.emit_nat_u64(fix.target_insns as u64)?;
    let blocks_e = em.emit_nat_u64(fix.tgt_fun.block_count() as u64)?;
    let sites_e = em.emit_nat_u64(fix.tgt_fun.site_count() as u64)?;
    let inlines_e = em.emit_nat_u64(fix.witness.inline_count() as u64)?;
    let dicts_e = em.emit_nat_u64(fix.witness.dict_specs.len() as u64)?;
    let types_e = em.emit_nat_u64(fix.witness.ty_map.len() as u64)?;

    // Share mono Core and InstWitness definitions once per checker process.
    let src_val = em.emit_app3(mk_fun_c, insns_e, blocks_e, types_e)?;
    let src_name = sname_copy("Bench", "SynthInst", "srcFun", cfg.insn_count as u64);
    let src_nid = em.emit_shared_def(&src_name, nat_ty, src_val, SharedDeclKind::MonoCore)?;
    let src_ref = em.emit_const0(src_nid)?;

    let tgt_val = em.emit_app3(mk_fun_c, insns_e, blocks_e, sites_e)?;
    let tgt_name = sname_copy("Bench", "SynthInst", "tgtFun", cfg.insn_count as u64);
    let tgt_nid = em.emit_shared_def(&tgt_name, nat_ty, tgt_val, SharedDeclKind::MonoCore)?;
    let tgt_ref = em.emit_const0(tgt_nid)?;

    let wit_val = em.emit_app3(mk_wit_c, inlines_e, dicts_e, types_e)?;
    let wit_name = sname_copy("Bench", "SynthInst", "witness", cfg.insn_count as u64);
    let wit_nid = em.emit_shared_def(&wit_name, nat_ty, wit_val, SharedDeclKind::MonoCore)?;
    let wit_ref = em.emit_const0(wit_nid)?;

    let mut c: u32 = 0u32;
    while c < cfg.copies
        invariant c <= cfg.copies
        decreases cfg.copies - c
    {
        let chk_e = em.emit_app3(inst_check_c, src_ref, tgt_ref, wit_ref)?;
        let thm_name = sname_copy(
            "Bench",
            "SynthInst",
            "check",
            ((cfg.insn_count as u64) << 16u32) | (c as u64),
        );
        em.emit_eq_refl_thm(&thm_name, eq_c, eq_refl_c, bool_ty, chk_e, bool_true)?;
        c += 1u32;
    }

    Result::Ok(em.finish_stream(cfg.copies, cfg.insn_count as u64))
}

/// Emits the matched 1-copy and 10-copy `Pcb.inst_check` NDJSON streams for `insn_count`.
pub fn emit_synth_inst_pair(
    prelude: ProcessPrelude,
    scenario_id: &str,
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
    let c1 = SynthInstConfig::preset(insn_count, COPIES_SINGLE);
    let c10 = SynthInstConfig::preset(insn_count, COPIES_TEN);
    let (one_copy, prelude_mid) = emit_synth_inst_ndjson(prelude, &c1)?;
    let (ten_copy, prelude_out) = emit_synth_inst_ndjson(prelude_mid, &c10)?;
    Result::Ok((
        BenchStreamPair {
            scenario_id: String::from_str(scenario_id),
            one_copy,
            ten_copy,
        },
        prelude_out,
    ))
}

/// Emits all three canonical `Pcb.inst_check` benchmark pairs (`63`, `1,000`, and `5,694` insns).
pub fn emit_all_synth_inst_benchmarks(
    prelude: ProcessPrelude,
) -> (res: Result<(Vec<BenchStreamPair>, ProcessPrelude), BenchErr>) with Alloc
    ensures match res {
        Result::Ok((pairs, _)) => pairs.len() == 3usize,
        Result::Err(_) => true,
    }
{
    let mut pairs = Vec::<BenchStreamPair>::with_capacity(3usize);
    let (p0, pre1) = emit_synth_inst_pair(prelude, "synth_inst_63", INST_SIZE_MEDIAN)?;
    pairs.push(p0);
    let (p1, pre2) = emit_synth_inst_pair(pre1, "synth_inst_1000", INST_SIZE_LARGE)?;
    pairs.push(p1);
    let (p2, pre3) = emit_synth_inst_pair(pre2, "synth_inst_5694", INST_SIZE_INFER_EXPR_TY)?;
    pairs.push(p2);
    Result::Ok((pairs, pre3))
}

// ---- Ghost Specifications & Budget Laws -------------------------------------------------------------

/// Ghost certificate target asserted by every emitted synthetic `inst_check` theorem (`Eq.refl`).
pub open(pub) ghost fn synth_inst_goal<Wo: Oracle, X: Exts>(
    inlined: &GhostTree<pcb::dialect::FunId, Fun<CoreD<Wo, X>>>,
    fa: &Fun<CoreD<Wo, X>>,
    fb: &Fun<CoreD<Wo, X>>,
    fi: &MachIface,
    w: &GhostInstWitness,
    callees: &GhostTree<pcb::dialect::FunId, MachIface>,
) -> bool {
    inst_check(inlined, fa, fb, fi, w, callees)
}

/// All three canonical `inst_check` presets (`63`, `1,000`, `5,694`) produce valid configs.
#[simp]
pub law canonical_inst_presets_valid()
    ensures SynthInstConfig::median_63(COPIES_SINGLE).is_valid()
        && SynthInstConfig::large_1000(COPIES_SINGLE).is_valid()
        && SynthInstConfig::infer_expr_ty_5694(COPIES_SINGLE).is_valid()
    by crush([
        SynthInstConfig::median_63,
        SynthInstConfig::large_1000,
        SynthInstConfig::infer_expr_ty_5694,
        SynthInstConfig::preset,
        SynthInstConfig::is_valid,
    ]);

/// The record cap for `infer_expr_ty` (`5,694` insns) is `227,760` NDJSON records (`<= 40/insn`).
#[simp]
pub law infer_expr_ty_inst_record_budget()
    ensures within_record_cap(227760, INST_SIZE_INFER_EXPR_TY as Nat)
        && !within_record_cap(227761, INST_SIZE_INFER_EXPR_TY as Nat)
    by crush([within_record_cap]);
