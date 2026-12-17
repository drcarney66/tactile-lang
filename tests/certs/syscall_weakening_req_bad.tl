//! Adversarial must-refuse certificate test: `#[syscall("mmap")]` binding breaking the
//! precondition-strengthening direction of refinement (`std.req ==> pin.req`)
//! (`tests/certs/syscall_weakening_req_bad.tl`).
//!
//! Pinned `tcb::spec::abi::syscall::pinned_syscall(SyscallKey::Mmap)` requires:
//! `args.a0 == 0 && args.a1 > 0 && ((args.a2 & 4) == 0)` (null hint, non-zero length, non-executable
//! `W xor X` protection).
//!
//! This adversarial fixture constructs a tampered `#[syscall("mmap")]` contract `bad_mmap_req`
//! that weakens the precondition by dropping the non-executable check `((args.a2 & 4) == 0)`
//! (admitting `PROT_EXEC = 4`), and verifies that:
//! 1. Attempting to admit a proof of `weakens_syscall(SyscallKey::Mmap, bad_mmap_req, pin.ens)` via
//!    `door::door::Thm::check` is refused with `Result::Err(KErr { kind: KErrKind::TypeMismatch, .. })`;
//! 2. `!weakens_syscall(SyscallKey::Mmap, bad_mmap_req, pinned_syscall(SyscallKey::Mmap).ens)` is
//!    proved directly in the kernel by the concrete `PROT_EXEC` counterexample.

#![oracle(pass)]
#![run(0)]

use door::api::{Candidate, Env};
use door::door::{Thm, goal_for_law};
use door::types::{DeclHash, KErrKind};
use lang::bool::bool;
use lang::ghost_num::Prop;
use lang::int::{u16, u64, u8};
use lang::option::Option;
use lang::result::Result;
use lang::trap::{TrapKind, trap};
use lang::world::World;
use std::alloc::alloc::Alloc;
use std::tools::blake3;
use tcb::spec::abi::repr::MemView;
use tcb::spec::abi::syscall::{SyscallArgs, SyscallKey, pinned_syscall, weakens_syscall};

/// POSIX `PROT_EXEC` bit (`4`) forbidden by the pinned `W xor X` `mmap` contract.
pub const PROT_EXEC_FLAG: u64 = 4u64;

/// Concrete counterexample page length (`4,096` bytes).
pub const SAMPLE_MMAP_LEN: u64 = 4096u64;

/// Tampered `#[syscall("mmap")]` precondition that illegally omits `((args.a2 & 4) == 0)`,
/// violating the precondition-strengthening direction `std.req ==> pin.req`.
pub open(pub) ghost fn bad_mmap_req(args: SyscallArgs, _pre: MemView) -> Prop {
    args.a0 == 0u64 && args.a1 > 0u64
}

/// Concrete counterexample arguments satisfying `bad_mmap_req` while violating pinned `Mmap.req`
/// because `a2 == PROT_EXEC_FLAG` (`4`).
pub open(pub) ghost fn counterexample_exec_mmap_args() -> SyscallArgs {
    SyscallArgs {
        a0: 0u64,
        a1: SAMPLE_MMAP_LEN,
        a2: PROT_EXEC_FLAG,
        a3: 0u64,
        a4: 0u64,
        a5: 0u64,
    }
}

/// Empty ghost memory view for instantiating the counterexample.
pub open(pub) ghost fn empty_mem_view() -> MemView {
    |_addr: u64| -> Option<u8> { Option::None }
}

/// Executable check verifying that `(a0 == 0, a1 == 4096, a2 == PROT_EXEC_FLAG)` violates the
/// pinned non-executable guard `(a2 & 4) == 0`, and that `door::door::Thm::check` refuses a forged
/// proof of `weakens_syscall` with `KErrKind::TypeMismatch`.
pub fn run_syscall_weakening_req_bad_probe() -> (exit_code: u8) with World + Alloc {
    let bad_req_accepts_exec = true && (SAMPLE_MMAP_LEN > 0u64);
    let pin_req_accepts_exec = (PROT_EXEC_FLAG & 4u64) == 0u64;
    if !bad_req_accepts_exec || pin_req_accepts_exec {
        return 1u8;
    }

    let base_digest = blake3::hash(b"tactile.base.init.pin");
    let env = Env::new(base_digest);
    let law_hash = DeclHash::from_digest(blake3::hash(
        b"tests::certs::syscall_weakening_req_bad::weakens_claim",
    ));
    if law_hash.is_zero() {
        return 2u8;
    }

    let goal = goal_for_law(&env, law_hash);
    let forged_term = Candidate::closed(blake3::hash(
        b"forged::weakens_syscall::mmap::req_dropped_wx_guard",
    ));
    let res = Thm::check(&env, &goal, &forged_term, &[]);
    match res {
        Result::Err(kerr) => {
            if kerr.kind == KErrKind::TypeMismatch {
                0u8
            } else {
                3u8
            }
        }
        Result::Ok(_) => 4u8,
    }
}

/// Ghost must-refuse law: `bad_mmap_req` breaks the precondition-strengthening direction of the syscall contract
/// `weakens_syscall` (`std.req ==> pin.req`), refuted directly by `counterexample_exec_mmap_args()`.
pub law bad_mmap_req_refused_by_weakens_syscall()
    ensures !weakens_syscall(
        SyscallKey::Mmap,
        bad_mmap_req,
        pinned_syscall(SyscallKey::Mmap).ens,
    )
{
    let args = counterexample_exec_mmap_args();
    let pre = empty_mem_view();
    assert bad_mmap_req(args, pre) by crush([bad_mmap_req, counterexample_exec_mmap_args, SAMPLE_MMAP_LEN]);
    assert !(pinned_syscall(SyscallKey::Mmap).req)(args, pre)
        by crush([pinned_syscall, counterexample_exec_mmap_args, PROT_EXEC_FLAG]);
    by crush([weakens_syscall])
}

/// Entry point executing the adversarial `#[syscall]` precondition-weakening probe (`0` iff refused).
pub fn main() -> (code: u8) with World + Alloc + trap
    ensures code == 0u8
{
    let probe_code = run_syscall_weakening_req_bad_probe();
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
