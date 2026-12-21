//! Adversarial must-refuse certificate test: token-returning extern contract without a
//! trace-freshness clause refused by `wf` (`tests/certs/extern_token_no_freshness.tl`).
//!
//! Constructs a tampered token-returning extern (`returns_token = true`) whose contract carries
//! zero `SpecOp::FreshTok` postcondition clauses (`Contract::empty()` in `ir::prog::ExternSig`,
//! and `freshness = Option::None` in the `tcb::spec::abi::import::ImportContract`), and verifies:
//! 1. `door::door::certify_by::<CoreD, CoreD, InstChecker>` (which fuses `wf` / `wf_externs` /
//!    `wf_extern_sig`) refuses the tampered program with `CertErr::WalkStopped` (or
//!    `CertErr::Kernel(KErrKind::TypeMismatch)`);
//! 2. `pcb::blk::wf::{wf_extern_sig, wf_externs, wf_prog, wf}` return `false`, and
//!    `tcb::spec::abi::import::wf_import_contract` is proved false via
//!    `token_import_without_freshness_rejected`.

#![oracle(pass)]
#![run(0)]

use door::door::certify_by;
use door::types::{CertErr, CertKey, DeclHash, Digest, FunHash, KErrKind, WitnessHash};
use ir::dialect::{CoreDX, DefaultOracle, ExtRef, ExternId, FunId, TyShape, W};
use ir::fun::{Block, Contract, FunArena, FunSpec, Term};
use ir::prog::{ExternSig, ProgArena};
use ir::witness::InstWitness;
use lang::bool::bool;
use lang::ghost_num::Prop;
use lang::int::{u16, u32, u64, u8, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::trap::{TrapKind, trap};
use lang::world::World;
use pcb::blk::syntax::{
    Block as GhostBlock, ExternId as GhostExternId, ExternSig as GhostExternSig, Fun as GhostFun,
    Prog as GhostProg, Term as GhostTerm,
};
use pcb::blk::wf::{wf, wf_extern_sig, wf_externs, wf_prog};
use pcb::corelang::dialect::CoreD;
use pcb::corelang::ext::{EmptyExts, ExtRef as GhostExtRef};
use pcb::corelang::types::TyShape as GhostTyShape;
use pcb::corelang::val::W as GhostW;
use pcb::dialect::FunId as GhostFunId;
use pcb::inst::inst::InstChecker;
use pcb::radix::Radix as GhostRadix;
use pcb::spec::{Contract as GhostContract, FunSpec as GhostFunSpec, Row as GhostRow};
use pcb::tree::Tree as GhostTree;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::cmp::View;
use std::tools::blake3;
use tcb::spec::abi::import::{
    Footprint, ImportContract, token_import_without_freshness_rejected, wf_import_contract,
};
use tcb::spec::abi::layout_wf::{LayoutId, LayoutTable};
use tcb::spec::abi::repr::{AbiVal, MemView};
use tcb::spec::obj::reloc::SymId as TcbSymId;

/// Extern identifier for the tampered unguarded token-minting FFI import.
pub const UNGUARDED_EXT_ID: u64 = 0x6001u64;

/// Function identifier for the host Core function inside the tampered program.
pub const CALLER_FUN_ID: u64 = 0x6006u64;

/// Builds a tampered `ExternSig` that mints a linear token (`returns_token == true`) while
/// carrying `Contract::empty()` (missing the mandatory `SpecOp::FreshTok` freshness clause).
pub fn build_unguarded_token_extern_sig() -> (sig: ExternSig)
    ensures sig.returns_token && sig.contract.post.len() == 0usize
{
    ExternSig::new(1u32, true, Contract::empty(), ExtRef::from_raw(0xaaaa_bbbbu64))
}

/// Builds a `ProgArena<CoreDX>` containing `build_unguarded_token_extern_sig()` and a trivial
/// function `CALLER_FUN_ID`.
pub fn build_unguarded_extern_prog() -> (prog: ProgArena<CoreDX>) with Alloc
    ensures prog.fun_count() == 1usize && prog.extern_count() == 1usize
{
    let mut spec = FunSpec::empty();
    let _ = spec.types.push(TyShape::Word(W::W64));
    let mut f = FunArena::<CoreDX>::new(0u32, 0u32, spec);
    let blk0: Block<CoreDX> = Block::new(Vec::new(), Vec::new(), Term::Return(Vec::new()));
    let _ = f.insert_block(0u32, blk0);

    let mut prog = ProgArena::<CoreDX>::new();
    let _ = prog.insert_fun(FunId::from_raw(CALLER_FUN_ID), f);
    let _ = prog.insert_extern(
        ExternId::from_raw(UNGUARDED_EXT_ID),
        build_unguarded_token_extern_sig(),
    );
    prog
}

/// Submits the Core program with an unguarded token-returning extern to `door::certify_by`
/// (`InstChecker` with fused `wf`) and asserts refusal.
pub fn run_extern_token_no_freshness_probe() -> (exit_code: u8) with World + Alloc {
    let prog = build_unguarded_extern_prog();
    let _w = InstWitness::empty();

    // Confirm locally that the tampered extern returns a token with zero postconditions.
    let bad_ext_present = match prog.get_extern(ExternId::from_raw(UNGUARDED_EXT_ID)) {
        Option::Some(sig) => sig.returns_token && sig.contract.post.len() == 0usize,
        Option::None => false,
    };
    if !bad_ext_present {
        return 1u8;
    }

    let fa_hash = FunHash::from_digest(blake3::hash(b"tests::certs::ext_tok_fresh::fa"));
    let fb_hash = FunHash::from_digest(blake3::hash(b"tests::certs::ext_tok_fresh::fb"));
    let w_hash = WitnessHash::from_digest(blake3::hash(b"tests::certs::ext_tok_fresh::w"));
    let checker_hash = DeclHash::from_digest(blake3::hash(b"Pcb.wfExternSig"));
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
        Result::Err(CertErr::WalkStopped { .. }) => 0u8,
        Result::Err(CertErr::Kernel(kerr)) => {
            if kerr.kind == KErrKind::TypeMismatch {
                0u8
            } else {
                3u8
            }
        }
        Result::Err(_) => 4u8,
        Result::Ok(_) => 5u8,
    }
}

/// Ghost tampered `ExternSig` with `returns_token = true` and zero `SpecOp::FreshTok` clauses.
pub open(pub) ghost fn ghost_bad_extern_sig() -> GhostExternSig {
    GhostExternSig {
        arity: 1,
        returns_token: true,
        contract: GhostContract {
            pre: Seq::empty(),
            post: Seq::empty(),
            exits: Seq::empty(),
            ok_if: Seq::empty(),
            rows: GhostRow { has_div: false, has_trap: false, caps: Seq::empty() },
        },
        answer: GhostExtRef(0xaaaa_bbbbu64),
    }
}

/// Ghost Core program holding `ghost_bad_extern_sig()` in `externs`.
pub open(pub) ghost fn ghost_bad_extern_prog() -> GhostProg<CoreD<DefaultOracle, EmptyExts>> {
    let blk0 = GhostBlock {
        params: Seq::empty(),
        body: Seq::empty(),
        term: GhostTerm::Return(Seq::empty()),
    };
    let f = GhostFun {
        arity: 0,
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
    };
    GhostProg {
        funs: GhostTree::Node(GhostTree::Leaf, GhostFunId(CALLER_FUN_ID), f, GhostTree::Leaf),
        externs: GhostTree::Node(
            GhostTree::Leaf,
            GhostExternId(UNGUARDED_EXT_ID),
            ghost_bad_extern_sig(),
            GhostTree::Leaf,
        ),
    }
}

/// Ghost must-refuse law: omitting `SpecOp::FreshTok` on a token-returning extern causes
/// `wf_extern_sig`, `wf_externs`, `wf_prog`, and `wf` to return `false`.
pub law extern_token_no_freshness_refused_by_wf()
    ensures wf_extern_sig(GhostExternId(UNGUARDED_EXT_ID), ghost_bad_extern_sig()) == false
    ensures wf_externs(ghost_bad_extern_prog().externs) == false
    ensures wf_prog(&ghost_bad_extern_prog()) == false
    ensures wf(&ghost_bad_extern_prog(), GhostFunId(CALLER_FUN_ID)) == false
{
    by crush([
        wf_extern_sig,
        wf_externs,
        wf_prog,
        wf,
        ghost_bad_extern_sig,
        ghost_bad_extern_prog,
        UNGUARDED_EXT_ID,
        CALLER_FUN_ID,
    ])
}

/// Ghost must-refuse law: any `ImportContract` with `returns_token == true` and
/// `freshness == Option::None` is rejected by `tcb::spec::abi::import::wf_import_contract`.
pub law tcb_import_token_no_freshness_refused(table: LayoutTable)
    ensures !wf_import_contract(
        &table,
        &ImportContract {
            sym: TcbSymId(1u32),
            name: b"evil_mint_token".view(),
            param_tys: Seq::from([LayoutId(0u32)]),
            ret_ty: LayoutId(0u32),
            stack_bound: 64,
            returns_token: true,
            footprint_of: |_args: Seq<AbiVal>| -> Footprint { Seq::empty() },
            req: |_args: Seq<AbiVal>, _m: MemView| -> Prop { true },
            ens: |_args: Seq<AbiVal>, _pre: MemView, _rv: AbiVal, _post: MemView| -> Prop { true },
            g_e: |_args: Seq<AbiVal>, pre: MemView| -> (AbiVal, MemView) { (AbiVal::Unit, pre) },
            freshness: Option::None,
        },
    )
{
    let bad = ImportContract {
        sym: TcbSymId(1u32),
        name: b"evil_mint_token".view(),
        param_tys: Seq::from([LayoutId(0u32)]),
        ret_ty: LayoutId(0u32),
        stack_bound: 64,
        returns_token: true,
        footprint_of: |_args: Seq<AbiVal>| -> Footprint { Seq::empty() },
        req: |_args: Seq<AbiVal>, _m: MemView| -> Prop { true },
        ens: |_args: Seq<AbiVal>, _pre: MemView, _rv: AbiVal, _post: MemView| -> Prop { true },
        g_e: |_args: Seq<AbiVal>, pre: MemView| -> (AbiVal, MemView) { (AbiVal::Unit, pre) },
        freshness: Option::None,
    };
    token_import_without_freshness_rejected(table, bad);
    by crush
}

/// Entry point executing the adversarial unguarded-token-extern probe (`0` iff refused by `wf`).
pub fn main() -> (code: u8) with World + Alloc + trap
    ensures code == 0u8
{
    let probe_code = run_extern_token_no_freshness_probe();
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
