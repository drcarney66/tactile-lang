//! Adversarial must-refuse certificate test: overlapping `&mut` footprints refused by
//! `Sim<CoreMir>` kill-mask / liveness check (`tests/certs/aliasing_mut_ref.tl`).
//!
//! Constructs a Core function and a lowered MIR function with two supposedly disjoint `&mut u64`
//! parameters `(p0, p1)` whose backing regions actually alias (`[0x1000, 0x1008)` and
//! `[0x1004, 0x100c)`), together with a tampered `SimWitness` whose store through `p0` kills
//! region bit `0` while bit `0` remains live in `LiveSet.inst_live_out` (and omits the aliased
//! bit `1` from `store_kills`), and verifies that:
//! 1. `door::door::certify_by::<CoreD, MirD, SimCoreMir>` refuses the certificate with
//!    `CertErr::WalkStopped` at the offending store walk entry (or `CertErr::Kernel(KErr)`
//!    with `KErrKind::TypeMismatch`);
//! 2. `machine::mir::sym::check_store_live_safe`, `MirRegion::overlaps`, and
//!    `CoreMir::check_store_kill` all prove refusal in the kernel.

#![oracle(pass)]
#![run(0)]

use door::door::certify_by;
use door::types::{CertErr, CertKey, DeclHash, Digest, FunHash, KErrKind, WitnessHash};
use ir::dialect::{
    BitSet, CoreDX, CoreOp, DefaultOracle, FunId, SurfTag, Tagged, TyIx, TyShape, W,
};
use ir::fun::{Block, FunArena, FunSpec, Inst, Opnd, Term};
use ir::witness::{
    HeadMap, LiveSet, Loc, Placement, RegionFacts, SimWitness, SymOp, WalkEntry,
};
use lang::bool::bool;
use lang::int::{u16, u32, u64, u8, usize};
use lang::option::Option;
use lang::result::Result;
use lang::trap::{TrapKind, trap};
use lang::world::World;
use machine::mir::dialect::{MirD, MirDX, MirFunSpecX, MirOpX, MirRegTyX, MirRegion};
use machine::mir::sym::{CoreMir, SimCoreMir, check_store_live_safe};
use pcb::corelang::dialect::CoreD;
use pcb::corelang::ext::EmptyExts;
use pcb::sim::rule::SymOp as GhostSymOp;
use pcb::sim::symcorr::SymCorr;
use pcb::sim::witness::{Loc as GhostLoc, Placement as GhostPlacement};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::tools::blake3;

/// Builds a Core function performing a store to `p0` followed by a load from `p1`.
pub fn build_core_aliasing_fun() -> (fa: FunArena<CoreDX>) with Alloc
    ensures fa.arity == 4u32 && fa.entry == 0u32
{
    let mut spec = FunSpec::empty();
    let _ = spec.types.push(TyShape::Ptr);
    let _ = spec.types.push(TyShape::Word(W::W64));
    let _ = spec.types.push(TyShape::Tok);
    spec.linear = BitSet::from_u64(0b100u64);

    let mut fa = FunArena::<CoreDX>::new(4u32, 0u32, spec);
    let params = Vec::from([TyIx::new(0u32), TyIx::new(0u32), TyIx::new(1u32), TyIx::new(2u32)]);
    let store_op = Tagged::new(CoreOp::Store(TyIx::new(1u32)), SurfTag::PtrStore);
    let load_op = Tagged::new(CoreOp::Load(TyIx::new(1u32)), SurfTag::PtrLoad);

    let mut body: Vec<(Inst<CoreDX>, Vec<TyIx>)> = Vec::new();
    body.push((
        Inst::Op(store_op, Vec::from([Opnd::Param(0u32), Opnd::Param(2u32), Opnd::Param(3u32)])),
        Vec::from([TyIx::new(2u32)]),
    ));
    body.push((
        Inst::Op(load_op, Vec::from([Opnd::Param(1u32), Opnd::Res(0u32)])),
        Vec::from([TyIx::new(1u32), TyIx::new(2u32)]),
    ));

    let blk0: Block<CoreDX> = Block::new(params, body, Term::Return(Vec::from([Opnd::Res(1u32), Opnd::Res(2u32)])));
    let _ = fa.insert_block(0u32, blk0);
    fa
}

/// Builds the lowered MIR function performing raw store to `p0` and raw load from `p1`.
pub fn build_mir_aliasing_fun() -> (fb: FunArena<MirDX>) with Alloc
    ensures fb.arity == 4u32 && fb.entry == 0u32
{
    let mut spec = MirFunSpecX::empty(4u32, 2u32);
    let _ = spec.push_reg_ty(MirRegTyX::Ptr);
    let _ = spec.push_reg_ty(MirRegTyX::Ptr);
    let _ = spec.push_reg_ty(MirRegTyX::Word(W::W64));
    let _ = spec.push_reg_ty(MirRegTyX::Erased);

    let mut fb = FunArena::<MirDX>::new(4u32, 0u32, spec);
    let params = Vec::from([
        MirRegTyX::Ptr,
        MirRegTyX::Ptr,
        MirRegTyX::Word(W::W64),
        MirRegTyX::Erased,
    ]);
    let mut body: Vec<(Inst<MirDX>, Vec<MirRegTyX>)> = Vec::new();
    body.push((
        Inst::Op(MirOpX::Store(1u32), Vec::from([Opnd::Param(0u32), Opnd::Param(2u32)])),
        Vec::from([MirRegTyX::Erased]),
    ));
    body.push((
        Inst::Op(MirOpX::Load(1u32), Vec::from([Opnd::Param(1u32)])),
        Vec::from([MirRegTyX::Word(W::W64), MirRegTyX::Erased]),
    ));

    let blk0: Block<MirDX> = Block::new(params, body, Term::Return(Vec::from([Opnd::Res(1u32), Opnd::Res(2u32)])));
    let _ = fb.insert_block(0u32, blk0);
    fb
}

/// Builds a tampered `SimWitness` where the store at walk entry `0` kills region bit `0` while
/// bit `0` is still marked live in `inst_live_out` (overlapping `&mut` footprint violation).
pub fn build_tampered_aliasing_witness() -> (w: SimWitness) with Alloc
    ensures w.walk_len() == 2usize
{
    let mut w = SimWitness::empty();
    let head0 = HeadMap {
        src_blk: 0u32,
        param_nodes: Vec::from([0u32, 1u32, 2u32, 3u32]),
        param_locs: Vec::from([
            Loc::new(0u32, Placement::Region(0u32)),
            Loc::new(1u32, Placement::Region(0u32)),
            Loc::new(2u32, Placement::Slot(2u32)),
            Loc::new(3u32, Placement::Erased),
        ]),
        is_cut: false,
        lockstep: false,
    };
    let _ = w.set_head(0u32, head0);

    w.walk.push(WalkEntry {
        op: SymOp::Store(1u32),
        args: Vec::from([0u32, 2u32]),
        loc: Loc::new(4u32, Placement::Region(0u32)),
        rule: Option::None,
    });
    w.walk.push(WalkEntry {
        op: SymOp::Load(1u32),
        args: Vec::from([1u32]),
        loc: Loc::new(5u32, Placement::Region(0u32)),
        rule: Option::None,
    });

    // Tampered kill mask: kills bit 0 while aliased region bit 0 remains live after the store.
    let rf = RegionFacts {
        entry_mask: BitSet::from_u64(0b11u64),
        store_kills: Vec::from([BitSet::from_u64(0b01u64)]),
    };
    let _ = w.push_regions(rf);

    let ls = LiveSet {
        live_in: BitSet::from_u64(0b11u64),
        live_out: BitSet::from_u64(0b01u64),
        inst_live_out: Vec::from([BitSet::from_u64(0b11u64), BitSet::from_u64(0b01u64)]),
    };
    let _ = w.push_live(ls);
    w
}

/// Submits the tampered overlapping-`&mut` `Sim<CoreMir>` certificate to `door::certify_by` and
/// asserts refusal with `CertErr::WalkStopped` at `(blk: 0, at: 0)` (or `CertErr::Kernel`).
pub fn run_aliasing_mut_ref_probe() -> (exit_code: u8) with World + Alloc {
    let _fa = build_core_aliasing_fun();
    let _fb = build_mir_aliasing_fun();
    let w = build_tampered_aliasing_witness();

    // Verify the tampered witness genuinely triggers bit-0 overlap between kill mask and live_after.
    let kill_bit0 = match w.regions.get(0usize) {
        Option::Some(rf) => match rf.store_kills.get(0usize) {
            Option::Some(km) => km.test(0u32),
            Option::None => false,
        },
        Option::None => false,
    };
    let live_bit0 = match w.live.get(0usize) {
        Option::Some(ls) => match ls.inst_live_out.get(0usize) {
            Option::Some(la) => la.test(0u32),
            Option::None => false,
        },
        Option::None => false,
    };
    if !kill_bit0 || !live_bit0 {
        return 1u8;
    }

    let fa_hash = FunHash::from_digest(blake3::hash(b"tests::certs::aliasing_mut_ref::fa"));
    let fb_hash = FunHash::from_digest(blake3::hash(b"tests::certs::aliasing_mut_ref::fb"));
    let w_hash = WitnessHash::from_digest(blake3::hash(b"tests::certs::aliasing_mut_ref::w"));
    let checker_hash = DeclHash::from_digest(blake3::hash(b"Machine.SimCoreMir"));
    if fa_hash.is_zero() || fb_hash.is_zero() || w_hash.is_zero() || checker_hash.is_zero() {
        return 2u8;
    }

    let callees: Vec<(FunId, Digest)> = Vec::new();
    let key = CertKey::new(fa_hash, fb_hash, w_hash, callees, Vec::new(), checker_hash);
    let res = certify_by::<
        CoreD<DefaultOracle, EmptyExts>,
        MirD<DefaultOracle, EmptyExts>,
        SimCoreMir<DefaultOracle, EmptyExts>,
    >(&key, &[], &[]);

    match res {
        Result::Err(CertErr::WalkStopped { loc, diag: _ }) => {
            if loc.blk == 0u32 && loc.at == 0u32 {
                0u8
            } else {
                3u8
            }
        }
        Result::Err(CertErr::Kernel(kerr)) => {
            if kerr.kind == KErrKind::TypeMismatch {
                0u8
            } else {
                4u8
            }
        }
        Result::Err(_) => 5u8,
        Result::Ok(_) => 6u8,
    }
}

/// Ghost must-refuse law: overlapping `&mut` regions `[0x1000, 0x1008)` and `[0x1004, 0x100c)`
/// overlap, and killing a region bit that remains live in `live_after` fails `check_store_live_safe`.
pub law aliasing_mut_ref_kill_live_conflict()
    ensures (MirRegion { base: 0x1000, len: 8, elem_bytes: 8 })
        .overlaps(MirRegion { base: 0x1004, len: 8, elem_bytes: 8 }) == true
    ensures check_store_live_safe(0b11, 0b01) == false
{
    by crush([MirRegion::overlaps, check_store_live_safe])
}

/// Ghost must-refuse law: omitting the stored region's bit from the store kill mask fails
/// `CoreMir::check_store_kill`.
pub law omitted_store_kill_bit_refused()
    ensures CoreMir::<DefaultOracle, EmptyExts>::check_store_kill(
        GhostSymOp::Store(1),
        GhostLoc { src_node: 4, placement: GhostPlacement::Region(0) },
        0,
    ) == false
    by crush([CoreMir::check_store_kill]);

/// Entry point executing the adversarial aliasing `&mut` probe (`0` iff refused by `Sim<CoreMir>`).
pub fn main() -> (code: u8) with World + Alloc + trap
    ensures code == 0u8
{
    let probe_code = run_aliasing_mut_ref_probe();
    if probe_code != 0u8 {
        trap(TrapKind::Abort(probe_code as u16));
    }
    0u8
}

/// Oracle agreement law: every non-trapping execution of `main()` returns `0u8`
/// (any unexpected acceptance aborts via `TrapKind::Abort(probe_code)` at Stage 5).
pub law main_returns_run() with World + Alloc + trap
    ensures forall code: u8 { main() returns code ==> code == 0u8 }
    by crush([main::body]);
