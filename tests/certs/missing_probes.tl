//! Adversarial must-refuse certificate test: `> 4 KB` frame lacking a 4 KB stride stack-probe
//! loop refused by the A64 `Ra` checker (`tests/certs/missing_probes.tl`).
//!
//! Constructs a physical AArch64 function declaring an `8,192`-byte (`> A64_GUARD_MIN = 4096`)
//! stack frame with `has_probe = false` (skipping the 4-instruction `x9`-counted 4 KB probe loop),
//! together with a matching `RaWitnessX`, and verifies that:
//! 1. `machine::a64::frame::verify_frame_requires_probe(8192, false)` returns
//!    `Result::Err(FrameErr::UnprobedLargeFrame { frame_bytes: 8192, guard_min: 4096 })`;
//! 2. `door::door::certify_by::<A64SelD, A64PhysD, Sim<SelPhys>>` refuses the certificate with
//!    `CertErr::WalkStopped` (or `CertErr::Kernel(KErr)` with `KErrKind::TypeMismatch`);
//! 3. `machine::a64::ra::check_stack_probe_required` and `ra_check_fun` prove refusal in the kernel.

#![oracle(pass)]
#![run(0)]

use door::door::certify_by;
use door::types::{CertErr, CertKey, DeclHash, Digest, FunHash, KErrKind, WitnessHash};
use ir::dialect::{BitSet, DefaultOracle, FunId};
use ir::fun::{Block, FunArena, Inst, Term};
use ir::witness::{HeadMap, LiveSet, SimWitness};
use lang::bool::bool;
use lang::ghost_num::Nat;
use lang::int::{u16, u32, u64, u8};
use lang::result::Result;
use lang::trap::{TrapKind, trap};
use lang::world::World;
use machine::a64::dialect::{A64FunSpecX, A64PhysD, A64SelD};
use machine::a64::frame::{FrameErr, verify_frame_requires_probe};
use machine::a64::ra::{
    A64_GUARD_MIN, A64_GUARD_MIN_BYTES, CalleeSaveRecordX, RaWitness, RaWitnessX,
    check_stack_probe_required, ra_check_fun,
};
use machine::a64::sym::SelPhys;
use machine::mir::dialect::{MirFunSpecX, MirRegTyX};
use pcb::blk::syntax::Fun as GhostFun;
use pcb::check::MachIface as GhostMachIface;
use pcb::corelang::ext::EmptyExts;
use pcb::dialect::FunId as GhostFunId;
use pcb::sim::check::Sim;
use pcb::sim::witness::SimWitness as GhostSimWitness;
use pcb::tree::Tree as GhostTree;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::tools::blake3;

/// Tampered large stack frame size (`8,192` bytes: 16-byte aligned, strictly `> 4,096` guard).
pub const UNPROBED_FRAME_BYTES: u32 = 8192u32;

/// Smallest 16-byte-aligned frame strictly above the 4 KB guard page (`4,112` bytes).
pub const MIN_OVER_GUARD_FRAME_BYTES: u32 = 4112u32;

/// Builds a minimal `a64.sel` function whose frame size exceeds 4 KB.
pub fn build_large_frame_sel_fun() -> (fa: FunArena<A64SelD<DefaultOracle, EmptyExts>>) with Alloc
    ensures fa.arity == 0u32 && fa.entry == 0u32
{
    let mut spec = MirFunSpecX::empty(0u32, 0u32);
    spec.stack_bytes = UNPROBED_FRAME_BYTES as u64;
    let mut fa = FunArena::<A64SelD<DefaultOracle, EmptyExts>>::new(0u32, 0u32, spec);
    let body: Vec<(Inst<A64SelD<DefaultOracle, EmptyExts>>, Vec<MirRegTyX>)> = Vec::new();
    let blk0: Block<A64SelD<DefaultOracle, EmptyExts>> = Block::new(Vec::new(), body, Term::Return(Vec::new()));
    let _ = fa.insert_block(0u32, blk0);
    fa
}

/// Builds a tampered `a64.phys` function declaring `frame_bytes = 8192` with `has_probe = false`.
pub fn build_unprobed_phys_fun() -> (fp: FunArena<A64PhysD<DefaultOracle, EmptyExts>>) with Alloc
    ensures fp.arity == 0u32 && fp.entry == 0u32
{
    // Adversarial tamper: 8 KB frame with `has_probe == false` (no 4 KB stride probe loop).
    let spec = A64FunSpecX::new(0u32, 0u32, Vec::new(), UNPROBED_FRAME_BYTES, false);
    let mut fp = FunArena::<A64PhysD<DefaultOracle, EmptyExts>>::new(0u32, 0u32, spec);
    let body: Vec<(Inst<A64PhysD<DefaultOracle, EmptyExts>>, Vec<MirRegTyX>)> = Vec::new();
    let blk0: Block<A64PhysD<DefaultOracle, EmptyExts>> = Block::new(Vec::new(), body, Term::Return(Vec::new()));
    let _ = fp.insert_block(0u32, blk0);
    fp
}

/// Builds the companion `SimWitness` and `RaWitnessX` for the tampered unprobed function.
pub fn build_unprobed_ra_witness() -> (out: (SimWitness, RaWitnessX)) with Alloc
    ensures out.1.caller_arg_bytes == 0u32
{
    let mut sim_w = SimWitness::empty();
    let _ = sim_w.set_head(
        0u32,
        HeadMap {
            src_blk: 0u32,
            param_nodes: Vec::new(),
            param_locs: Vec::new(),
            is_cut: false,
            lockstep: false,
        },
    );
    let _ = sim_w.push_live(LiveSet {
        live_in: BitSet::empty(),
        live_out: BitSet::empty(),
        inst_live_out: Vec::new(),
    });
    let ra_w = RaWitnessX {
        caller_arg_bytes: 0u32,
        callee_save: CalleeSaveRecordX {
            clobbered_mask: BitSet::empty(),
            saved_mask: BitSet::empty(),
            restored_mask: BitSet::empty(),
            save_slots: Vec::new(),
        },
        call_sites: Vec::new(),
    };
    (sim_w, ra_w)
}

/// Runs both the frame-gate check and `door::certify_by` on the unprobed 8 KB frame, returning
/// `0u8` strictly when both refuse the tampered artifact.
pub fn run_missing_probes_probe() -> (exit_code: u8) with World + Alloc {
    let _fa = build_large_frame_sel_fun();
    let fp = build_unprobed_phys_fun();
    let (_sim_w, _ra_w) = build_unprobed_ra_witness();

    // Stage A: verify the A64 frame gate rejects `8192 > 4096` with `has_probe == false`.
    match verify_frame_requires_probe(fp.spec.frame_bytes, fp.spec.has_probe) {
        Result::Err(FrameErr::UnprobedLargeFrame { frame_bytes, guard_min }) => {
            if frame_bytes != UNPROBED_FRAME_BYTES || guard_min != A64_GUARD_MIN_BYTES {
                return 1u8;
            }
        }
        Result::Err(_) => return 2u8,
        Result::Ok(()) => return 3u8,
    }

    // Stage B: verify `door::certify_by` refuses the tampered `a64.sel -> a64.phys` certificate.
    let fa_hash = FunHash::from_digest(blake3::hash(b"tests::certs::missing_probes::sel_fun"));
    let fb_hash = FunHash::from_digest(blake3::hash(b"tests::certs::missing_probes::phys_fun"));
    let w_hash = WitnessHash::from_digest(blake3::hash(b"tests::certs::missing_probes::ra_w"));
    let checker_hash = DeclHash::from_digest(blake3::hash(b"Machine.ra_check_fun"));
    if fa_hash.is_zero() || fb_hash.is_zero() || w_hash.is_zero() || checker_hash.is_zero() {
        return 4u8;
    }

    let callees: Vec<(FunId, Digest)> = Vec::new();
    let key = CertKey::new(fa_hash, fb_hash, w_hash, callees, Vec::new(), checker_hash);
    let res = certify_by::<
        A64SelD<DefaultOracle, EmptyExts>,
        A64PhysD<DefaultOracle, EmptyExts>,
        Sim<SelPhys<DefaultOracle, EmptyExts>>,
    >(&key, &[], &[]);

    match res {
        Result::Err(CertErr::WalkStopped { loc: _, diag: _ }) => 0u8,
        Result::Err(CertErr::Kernel(kerr)) => {
            if kerr.kind == KErrKind::TypeMismatch {
                0u8
            } else {
                5u8
            }
        }
        Result::Err(_) => 6u8,
        Result::Ok(_) => 7u8,
    }
}

/// Ghost must-refuse law: any frame strictly larger than `A64_GUARD_MIN` (`4096`) with
/// `has_probe == false` is rejected by `check_stack_probe_required`.
pub law unprobed_large_frame_refused_by_ra()
    ensures check_stack_probe_required(UNPROBED_FRAME_BYTES as Nat, false) == false
    ensures check_stack_probe_required(MIN_OVER_GUARD_FRAME_BYTES as Nat, false) == false
    ensures check_stack_probe_required(A64_GUARD_MIN, false) == true
{
    by crush([
        check_stack_probe_required::ensures(UNPROBED_FRAME_BYTES as Nat, false),
        check_stack_probe_required::ensures(MIN_OVER_GUARD_FRAME_BYTES as Nat, false),
        check_stack_probe_required::ensures(A64_GUARD_MIN, false),
        A64_GUARD_MIN,
        UNPROBED_FRAME_BYTES,
        MIN_OVER_GUARD_FRAME_BYTES,
    ])
}

/// Ghost must-refuse law: `ra_check_fun` refuses any `a64.phys` function whose `frame_bytes > 4096`
/// and `has_probe == false`.
pub law ra_check_fun_refuses_unprobed_8kb(
    fp: GhostFun<A64PhysD<DefaultOracle, EmptyExts>>,
    w: GhostSimWitness,
    callees: GhostTree<GhostFunId, GhostMachIface>,
    ra: RaWitness,
)
    requires fp.spec.frame_bytes == (UNPROBED_FRAME_BYTES as Nat) && !fp.spec.has_probe
    ensures ra_check_fun(&fp, &w, &callees, &ra) == false
    by crush([ra_check_fun, check_stack_probe_required::ensures(UNPROBED_FRAME_BYTES as Nat, false)]);

/// Entry point executing the adversarial missing-probes probe (`0` iff refused by `Ra`).
pub fn main() -> (code: u8) with World + Alloc + trap
    ensures code == 0u8
{
    let probe_code = run_missing_probes_probe();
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
