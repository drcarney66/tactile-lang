//! Adversarial must-refuse certificate test: linear permission token used twice refused by Core
//! `wf` (`tests/certs/duplicated_linear_token.tl`).
//!
//! Constructs a Core function `b0(tok: Tok)` whose single instruction passes `Opnd::Param(0)`
//! TWICE to `CoreOp::TokOp(TokPrim::Join)` (attempting to duplicate an exclusive linear memory
//! token into `Tok::Pair(tok, tok)`), violating single-use linear slot tracking (`live_lin`),
//! and verifies that:
//! 1. `door::door::certify_by::<CoreD, CoreD, InstChecker>` (which fuses `wf`) refuses the
//!    certificate with `CertErr::WalkStopped` (or `CertErr::Kernel(KErrKind::TypeMismatch)`);
//! 2. `pcb::blk::wf::{contains_token, wf_fun, wf_prog, wf}` evaluate to `false` in the kernel.

#![oracle(pass)]
#![run(0)]

use door::door::certify_by;
use door::types::{CertErr, CertKey, DeclHash, Digest, FunHash, KErrKind, WitnessHash};
use ir::dialect::{
    BitSet, CoreDX, CoreOp, DefaultOracle, FunId, SurfTag, Tagged, TokPrim, TyIx, TyShape,
};
use ir::fun::{Block, FunArena, FunSpec, Inst, Opnd, Term};
use ir::prog::ProgArena;
use ir::witness::InstWitness;
use lang::bool::bool;
use lang::int::{u16, u32, u64, u8, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::trap::{TrapKind, trap};
use lang::world::World;
use pcb::blk::syntax::{
    Block as GhostBlock, Fun as GhostFun, Inst as GhostInst, Opnd as GhostOpnd, Prog as GhostProg,
    Term as GhostTerm,
};
use pcb::blk::wf::{contains_token, wf, wf_fun, wf_prog};
use pcb::corelang::dialect::CoreD;
use pcb::corelang::ext::EmptyExts;
use pcb::corelang::ops::{CoreOp as GhostCoreOp, Tagged as GhostTagged};
use pcb::corelang::tags::SurfTag as GhostSurfTag;
use pcb::corelang::tok::TokPrim as GhostTokPrim;
use pcb::corelang::types::{TyIx as GhostTyIx, TyShape as GhostTyShape};
use pcb::dialect::FunId as GhostFunId;
use pcb::inst::inst::InstChecker;
use pcb::radix::Radix as GhostRadix;
use pcb::spec::{Contract as GhostContract, FunSpec as GhostFunSpec, Row as GhostRow};
use pcb::tree::Tree as GhostTree;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::tools::blake3;

/// Function ID of the tampered token-duplicating Core function.
pub const DUP_TOK_FUN_ID: u64 = 0x5005u64;

/// Builds a tampered Core function whose block `b0(tok)` passes linear slot `Opnd::Param(0)`
/// twice to `CoreOp::TokOp(TokPrim::Join)`.
pub fn build_duplicated_token_fun() -> (f: FunArena<CoreDX>) with Alloc
    ensures f.arity == 1u32 && f.entry == 0u32
{
    let mut spec = FunSpec::empty();
    let _ = spec.types.push(TyShape::Tok);
    // Bit 0 marks `TyIx(0)` (`TyShape::Tok`) as linear.
    spec.linear = BitSet::from_u64(0b1u64);

    let mut f = FunArena::<CoreDX>::new(1u32, 0u32, spec);
    let join_op = Tagged::new(
        CoreOp::TokOp(TokPrim::Join),
        SurfTag::TokManip(TokPrim::Join),
    );
    // Adversarial tamper: duplicate linear token `Opnd::Param(0)` as both operands of `Join`!
    let mut body: Vec<(Inst<CoreDX>, Vec<TyIx>)> = Vec::new();
    body.push((
        Inst::Op(join_op, Vec::from([Opnd::Param(0u32), Opnd::Param(0u32)])),
        Vec::from([TyIx::new(0u32)]),
    ));

    let blk0: Block<CoreDX> = Block::new(
        Vec::from([TyIx::new(0u32)]),
        body,
        Term::Return(Vec::from([Opnd::Res(0u32)])),
    );
    let _ = f.insert_block(0u32, blk0);
    f
}

/// Wraps `build_duplicated_token_fun()` inside a `ProgArena<CoreDX>`.
pub fn build_duplicated_token_prog() -> (p: ProgArena<CoreDX>) with Alloc
    ensures p.fun_count() == 1usize
{
    let mut p = ProgArena::<CoreDX>::new();
    let _ = p.insert_fun(FunId::from_raw(DUP_TOK_FUN_ID), build_duplicated_token_fun());
    p
}

/// Submits the duplicated-linear-token Core function to `door::certify_by` (via `InstChecker`
/// with fused `wf`) and verifies refusal.
pub fn run_duplicated_linear_token_probe() -> (exit_code: u8) with World + Alloc {
    let prog = build_duplicated_token_prog();
    let mut w = InstWitness::empty();
    let _ = w.ty_map.push(TyIx::new(0u32));

    // Confirm locally that the linear bitset marks `TyIx(0)` linear.
    let is_lin0 = match prog.get_fun(FunId::from_raw(DUP_TOK_FUN_ID)) {
        Option::Some(fd) => fd.spec.linear.test(0u32),
        Option::None => false,
    };
    if !is_lin0 {
        return 1u8;
    }

    let fa_hash = FunHash::from_digest(blake3::hash(b"tests::certs::dup_tok::fa"));
    let fb_hash = FunHash::from_digest(blake3::hash(b"tests::certs::dup_tok::fb"));
    let w_hash = WitnessHash::from_digest(blake3::hash(b"tests::certs::dup_tok::w"));
    let checker_hash = DeclHash::from_digest(blake3::hash(b"Pcb.wf"));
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

/// Ghost Core function duplicating linear `Opnd::Param(0)` in `CoreOp::TokOp(TokPrim::Join)`.
pub open(pub) ghost fn ghost_dup_tok_fun() -> GhostFun<CoreD<DefaultOracle, EmptyExts>> {
    let ty0: GhostTyIx = 0;
    let join_op = GhostTagged::new(
        GhostCoreOp::TokOp(GhostTokPrim::Join),
        GhostSurfTag::TokManip(GhostTokPrim::Join),
    );
    let blk0 = GhostBlock {
        params: Seq::from([ty0]),
        body: Seq::from([(
            GhostInst::Op(join_op, Seq::from([GhostOpnd::Param(0), GhostOpnd::Param(0)])),
            Seq::from([ty0]),
        )]),
        term: GhostTerm::Return(Seq::from([GhostOpnd::Res(0)])),
    };
    GhostFun {
        arity: 1,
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
            types: GhostRadix::of_seq(Seq::from([GhostTyShape::Tok])),
            linear: 1,
            exts: GhostTree::Leaf,
        },
    }
}

/// Ghost Core program holding `ghost_dup_tok_fun()` at `GhostFunId(DUP_TOK_FUN_ID)`.
pub open(pub) ghost fn ghost_dup_tok_prog() -> GhostProg<CoreD<DefaultOracle, EmptyExts>> {
    GhostProg {
        funs: GhostTree::Node(
            GhostTree::Leaf,
            GhostFunId(DUP_TOK_FUN_ID),
            ghost_dup_tok_fun(),
            GhostTree::Leaf,
        ),
        externs: GhostTree::Leaf,
    }
}

/// Ghost must-refuse law: `TyIx(0)` (`TyShape::Tok`) is linear under `contains_token`, and
/// duplicating `Param(0)` in `TokPrim::Join` makes `wf_fun`, `wf_prog`, and `wf` return `false`.
pub law duplicated_linear_token_refused_by_wf()
    ensures contains_token(GhostRadix::of_seq(Seq::from([GhostTyShape::Tok])), 1, 0)
        == true
    ensures wf_fun(&ghost_dup_tok_prog(), GhostFunId(DUP_TOK_FUN_ID), &ghost_dup_tok_fun()) == false
    ensures wf_prog(&ghost_dup_tok_prog()) == false
    ensures wf(&ghost_dup_tok_prog(), GhostFunId(DUP_TOK_FUN_ID)) == false
{
    by crush([
        contains_token,
        wf_fun,
        wf_prog,
        wf,
        ghost_dup_tok_fun,
        ghost_dup_tok_prog,
        DUP_TOK_FUN_ID,
    ])
}

/// Entry point executing the adversarial duplicated-linear-token probe (`0` iff refused by `wf`).
pub fn main() -> (code: u8) with World + Alloc + trap
    ensures code == 0u8
{
    let probe_code = run_duplicated_linear_token_probe();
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
