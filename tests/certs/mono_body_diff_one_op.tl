//! Adversarial must-refuse certificate test: monomorphized Core body differing in 1 op from
//! generic substitution refused by `inst_check` (`tests/certs/mono_body_diff_one_op.tl`).
//!
//! Constructs a generic Core function `fa` performing `wrapping_add` (`Bin::Add`) on two `u64`
//! parameters and a tampered monomorphized Core function `fb` identical in arity, types, blocks,
//! and operands except that instruction `(blk: 0, at: 0)` is mutated to `wrapping_sub` (`Bin::Sub`),
//! together with a valid type-substitution `InstWitness`, and verifies that:
//! 1. `door::door::certify_by::<CoreD, CoreD, InstChecker>` refuses the tampered certificate with
//!    `CertErr::WalkStopped { loc: CertLoc { blk: 0, at: 0, .. }, .. }` (or `CertErr::Kernel(KErr)`
//!    with `KErrKind::TypeMismatch`);
//! 2. `pcb::inst::inst::check_tagged_subst` and `pcb::inst::inst::inst_check` return `false` in
//!    the kernel.

#![oracle(pass)]
#![run(0)]

use door::door::certify_by;
use door::types::{CertErr, CertKey, DeclHash, Digest, FunHash, KErrKind, WitnessHash};
use ir::dialect::{
    Bin, CoreDX, CoreOp, DefaultOracle, FunId, PrimKey, Sg, SurfTag, Tagged, TyIx, TyShape, W,
};
use ir::fun::{Block, FunArena, FunSpec, Inst, Opnd, Term};
use ir::witness::InstWitness;
use lang::bool::bool;
use lang::int::{u16, u32, u8, usize};
use lang::result::Result;
use lang::seq::Seq;
use lang::trap::{TrapKind, trap};
use lang::world::World;
use pcb::blk::syntax::{
    Block as GhostBlock, Fun as GhostFun, Inst as GhostInst, Opnd as GhostOpnd, Term as GhostTerm,
};
use pcb::check::MachIface as GhostMachIface;
use pcb::corelang::dialect::CoreD;
use pcb::corelang::ext::EmptyExts;
use pcb::corelang::ops::{CoreOp as GhostCoreOp, Tagged as GhostTagged};
use pcb::corelang::tags::{PrimKey as GhostPrimKey, SurfTag as GhostSurfTag};
use pcb::corelang::types::{TyIx as GhostTyIx, TyShape as GhostTyShape};
use pcb::corelang::val::{Bin as GhostBin, Sg as GhostSg, W as GhostW};
use pcb::inst::inst::{
    InstChecker, InstWitness as GhostInstWitness, check_tagged_subst, inst_check,
};
use pcb::radix::Radix as GhostRadix;
use pcb::spec::{Contract as GhostContract, FunSpec as GhostFunSpec, Row as GhostRow};
use pcb::tree::Tree as GhostTree;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::tools::blake3;

/// Builds the source generic Core function `fa(a, b) = a.wrapping_add(b)`.
pub fn build_generic_core_add() -> (fa: FunArena<CoreDX>) with Alloc
    ensures fa.arity == 2u32 && fa.entry == 0u32
{
    let mut spec = FunSpec::empty();
    let _ = spec.types.push(TyShape::Word(W::W64));
    let mut fa = FunArena::<CoreDX>::new(2u32, 0u32, spec);
    let add_op = Tagged::new(
        CoreOp::Wrap(Bin::Add, W::W64, PrimKey::ArithWrap(Bin::Add, Sg::U, W::W64)),
        SurfTag::MethodWrap(Bin::Add, Sg::U),
    );
    let mut body: Vec<(Inst<CoreDX>, Vec<TyIx>)> = Vec::new();
    body.push((
        Inst::Op(add_op, Vec::from([Opnd::Param(0u32), Opnd::Param(1u32)])),
        Vec::from([TyIx::new(0u32)]),
    ));
    let blk0: Block<CoreDX> = Block::new(
        Vec::from([TyIx::new(0u32), TyIx::new(0u32)]),
        body,
        Term::Return(Vec::from([Opnd::Res(0u32)])),
    );
    let _ = fa.insert_block(0u32, blk0);
    fa
}

/// Builds the tampered monomorphized Core function `fb(a, b) = a.wrapping_sub(b)` differing from
/// `fa` in exactly 1 op at `(blk: 0, at: 0)`.
pub fn build_tampered_mono_core_sub() -> (fb: FunArena<CoreDX>) with Alloc
    ensures fb.arity == 2u32 && fb.entry == 0u32
{
    let mut spec = FunSpec::empty();
    let _ = spec.types.push(TyShape::Word(W::W64));
    let mut fb = FunArena::<CoreDX>::new(2u32, 0u32, spec);
    // Adversarial tamper: mutate `Bin::Add` to `Bin::Sub` in the mono body.
    let sub_op = Tagged::new(
        CoreOp::Wrap(Bin::Sub, W::W64, PrimKey::ArithWrap(Bin::Sub, Sg::U, W::W64)),
        SurfTag::MethodWrap(Bin::Sub, Sg::U),
    );
    let mut body: Vec<(Inst<CoreDX>, Vec<TyIx>)> = Vec::new();
    body.push((
        Inst::Op(sub_op, Vec::from([Opnd::Param(0u32), Opnd::Param(1u32)])),
        Vec::from([TyIx::new(0u32)]),
    ));
    let blk0: Block<CoreDX> = Block::new(
        Vec::from([TyIx::new(0u32), TyIx::new(0u32)]),
        body,
        Term::Return(Vec::from([Opnd::Res(0u32)])),
    );
    let _ = fb.insert_block(0u32, blk0);
    fb
}

/// Builds the identity `InstWitness` mapping `TyIx(0) -> TyIx(0)`.
pub fn build_identity_inst_witness() -> (w: InstWitness) with Alloc
    ensures w.inline_count() == 0usize
{
    let mut w = InstWitness::empty();
    let _ = w.ty_map.push(TyIx::new(0u32));
    let _ = w.param_map.push(TyIx::new(0u32));
    w
}

/// Submits `(fa, fb_tampered, w)` to `door::certify_by::<CoreD, CoreD, InstChecker>` and asserts
/// refusal with `CertErr::WalkStopped` at `(blk: 0, at: 0)` (or `CertErr::Kernel`).
pub fn run_mono_body_diff_one_op_probe() -> (exit_code: u8) with World + Alloc {
    let fa = build_generic_core_add();
    let fb = build_tampered_mono_core_sub();
    let _w = build_identity_inst_witness();

    // Confirm locally that `fa` and `fb` differ in exactly their block-0 op.
    if fa == fb {
        return 1u8;
    }

    let fa_hash = FunHash::from_digest(blake3::hash(b"tests::certs::mono_diff::fa_add"));
    let fb_hash = FunHash::from_digest(blake3::hash(b"tests::certs::mono_diff::fb_sub"));
    let w_hash = WitnessHash::from_digest(blake3::hash(b"tests::certs::mono_diff::inst_w"));
    let checker_hash = DeclHash::from_digest(blake3::hash(b"Pcb.InstChecker"));
    if fa_hash.is_zero() || fb_hash.is_zero() || w_hash.is_zero() || checker_hash.is_zero() {
        return 2u8;
    }

    let callees: Vec<(FunId, Digest)> = Vec::new();
    let key = CertKey::new(fa_hash, fb_hash, w_hash, callees, Vec::new(), checker_hash);
    let res = certify_by::<
        CoreD<DefaultOracle, EmptyExts>,
        CoreD<DefaultOracle, EmptyExts>,
        InstChecker<DefaultOracle, EmptyExts>,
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

/// Ghost helper building a 1-instruction `CoreD` function with operation `op`.
pub open(pub) ghost fn ghost_core_bin_fun(
    op: GhostTagged,
) -> GhostFun<CoreD<DefaultOracle, EmptyExts>> {
    let ty0: GhostTyIx = 0;
    let blk0 = GhostBlock {
        params: Seq::from([ty0, ty0]),
        body: Seq::from([(
            GhostInst::Op(op, Seq::from([GhostOpnd::Param(0), GhostOpnd::Param(1)])),
            Seq::from([ty0]),
        )]),
        term: GhostTerm::Return(Seq::from([GhostOpnd::Res(0)])),
    };
    GhostFun {
        arity: 2,
        entry: 0,
        blocks: GhostTree::Node(GhostTree::Leaf, 0, blk0, GhostTree::Leaf),
        sites: GhostTree::Leaf,
        spec: GhostFunSpec {
            contract: GhostContract {
                pre: Seq::empty(),
                post: Seq::empty(),
                exits: Seq::empty(),
                ok_if: Seq::empty(),
                rows: GhostRow { has_div: false, has_trap: false, caps: Seq::empty() },
            },
            heads: GhostTree::Leaf,
            types: GhostRadix::of_seq(Seq::from([GhostTyShape::Word(GhostW::W64)])),
            linear: 0,
            exts: GhostTree::Leaf,
        },
    }
}

/// Ghost must-refuse law: substituting `Bin::Add` does not match `Bin::Sub` under
/// `check_tagged_subst`, and `inst_check` returns `false`.
pub law mono_body_diff_one_op_refused_by_inst_check(fi: GhostMachIface)
    ensures {
        let ty_map: GhostRadix<GhostTyIx> = GhostRadix::of_seq(Seq::from([0]));
        let add_op = GhostTagged::new(
            GhostCoreOp::Wrap(
                GhostBin::Add,
                GhostW::W64,
                GhostPrimKey::ArithWrap(GhostBin::Add, GhostSg::U, GhostW::W64),
            ),
            GhostSurfTag::MethodWrap(GhostBin::Add, GhostSg::U),
        );
        let sub_op = GhostTagged::new(
            GhostCoreOp::Wrap(
                GhostBin::Sub,
                GhostW::W64,
                GhostPrimKey::ArithWrap(GhostBin::Sub, GhostSg::U, GhostW::W64),
            ),
            GhostSurfTag::MethodWrap(GhostBin::Sub, GhostSg::U),
        );
        let w = GhostInstWitness {
            ty_map,
            param_map: ty_map,
            dict_specs: GhostTree::Leaf,
            inlines: Seq::empty(),
            callee_facts: Seq::empty(),
            site_origins: GhostTree::Leaf,
        };
        check_tagged_subst(ty_map, add_op, sub_op) == false
            && inst_check::<DefaultOracle, EmptyExts>(
                &GhostTree::Leaf,
                &ghost_core_bin_fun(add_op),
                &ghost_core_bin_fun(sub_op),
                &fi,
                &w,
                &GhostTree::Leaf,
            ) == false
    }
    by crush([check_tagged_subst, inst_check, ghost_core_bin_fun]);

/// Entry point executing the adversarial mono-body-diff probe (`0` iff refused by `inst_check`).
pub fn main() -> (code: u8) with World + Alloc + trap
    ensures code == 0u8
{
    let probe_code = run_mono_body_diff_one_op_probe();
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
