//! Adversarial must-refuse certificate test: `#[syscall("write")]` binding breaking the
//! postcondition-weakening direction of refinement (`pin.ens ==> std.ens` under `std.req`)
//! (`tests/certs/syscall_weakening_ens_bad.tl`).
//!
//! Pinned `tcb::spec::abi::syscall::pinned_syscall(SyscallKey::Write)` ensures:
//! `(is_syscall_err(r) || r <= args.a2) && mem_unchanged_outside(pre, post, 0, 0)`, explicitly
//! permitting POSIX short writes (`0 <= r < args.a2`) and `-errno` error returns.
//!
//! This adversarial fixture constructs a tampered `#[syscall("write")]` postcondition
//! `bad_write_ens` claiming `r == args.a2` (stronger than the kernel's pinned guarantee), and
//! verifies that:
//! 1. Attempting to admit a proof of `weakens_syscall(SyscallKey::Write, pin.req, bad_write_ens)`
//!    via `door::door::Thm::check` is refused with
//!    `Result::Err(KErr { kind: KErrKind::TypeMismatch, .. })`;
//! 2. `!weakens_syscall(SyscallKey::Write, pinned_syscall(SyscallKey::Write).req, bad_write_ens)`
//!    is proved directly in the kernel by a concrete short-write counterexample (`r = 4 < 16`).

#![oracle(pass)]
#![run(0)]

use door::api::{Candidate, Env};
use door::door::{Thm, goal_for_law};
use door::types::{DeclHash, KErrKind};
use lang::bool::bool;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u16, u64, u8};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::trap::{TrapKind, trap};
use lang::world::World;
use std::alloc::alloc::Alloc;
use std::tools::blake3;
use tcb::spec::abi::import::MemRange;
use tcb::spec::abi::repr::{MemView, read_mem_slice};
use tcb::spec::abi::syscall::{
    SyscallArgs, SyscallEns, SyscallKey, is_syscall_err, mem_unchanged_outside, pinned_syscall,
    plain_ens, weakens_syscall,
};

/// Requested write byte count (`16` bytes) in the counterexample.
pub const WRITE_REQ_LEN: u64 = 16u64;

/// Valid POSIX short-write return count (`4 < 16`) allowed by `pinned_syscall(SyscallKey::Write)`.
pub const SHORT_WRITE_RET: u64 = 4u64;

/// Tampered `#[syscall("write")]` postcondition illegally strengthening `pin.ens` by asserting
/// that `write` always writes all `args.a2` bytes (`r == args.a2`), violating `pin.ens ==> std.ens`.
pub open(pub) ghost fn bad_write_ens() -> SyscallEns {
    plain_ens(|a: SyscallArgs, pre: MemView, r: u64, post: MemView| -> Prop {
        r == a.a2 && mem_unchanged_outside(pre, post, 0u64, 0)
    })
}

/// Concrete counterexample arguments (`fd = 1, buf = 0x1000, len = 16`) satisfying pinned `Write.req`.
pub open(pub) ghost fn counterexample_write_args() -> SyscallArgs {
    SyscallArgs {
        a0: 1u64,
        a1: 0x1000u64,
        a2: WRITE_REQ_LEN,
        a3: 0u64,
        a4: 0u64,
        a5: 0u64,
    }
}

/// Total readable ghost memory view where every address holds `0u8`.
pub open(pub) ghost fn zero_filled_mem() -> MemView {
    |_addr: u64| -> Option<u8> { Option::Some(0u8) }
}

/// Verifies locally that `SHORT_WRITE_RET = 4` satisfies pinned `Write`'s bound `r <= 16` while
/// failing `r == 16`, and confirms `door::door::Thm::check` refuses a forged `weakens_syscall`
/// proof with `KErrKind::TypeMismatch`.
pub fn run_syscall_weakening_ens_bad_probe() -> (exit_code: u8) with World + Alloc {
    let pin_allows_short = is_syscall_err(SHORT_WRITE_RET) || (SHORT_WRITE_RET <= WRITE_REQ_LEN);
    let bad_allows_short = SHORT_WRITE_RET == WRITE_REQ_LEN;
    if !pin_allows_short || bad_allows_short {
        return 1u8;
    }

    let base_digest = blake3::hash(b"tactile.base.init.pin");
    let env = Env::new(base_digest);
    let law_hash = DeclHash::from_digest(blake3::hash(
        b"tests::certs::syscall_weakening_ens_bad::weakens_claim",
    ));
    if law_hash.is_zero() {
        return 2u8;
    }

    let goal = goal_for_law(&env, law_hash);
    let forged_term = Candidate::closed(blake3::hash(
        b"forged::weakens_syscall::write::ens_forbids_short_write",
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

/// Ghost must-refuse law: `bad_write_ens()` breaks the postcondition-weakening direction of the syscall contract
/// `weakens_syscall` (`pin.ens ==> std.ens`), refuted by the `SHORT_WRITE_RET = 4` counterexample.
pub law bad_write_ens_refused_by_weakens_syscall()
    ensures !weakens_syscall(
        SyscallKey::Write,
        pinned_syscall(SyscallKey::Write).req,
        bad_write_ens(),
    )
{
    let args = counterexample_write_args();
    let mem = zero_filled_mem();
    let stk = MemRange { base: 0x7000_0000u64, len: 4096u64 };
    assert read_mem_slice(mem, args.a1, args.a2 as Nat).is_some()
        by crush([read_mem_slice, zero_filled_mem, counterexample_write_args, WRITE_REQ_LEN]);
    assert (pinned_syscall(SyscallKey::Write).req)(args, mem)
        by crush([pinned_syscall, counterexample_write_args, WRITE_REQ_LEN]);
    assert (pinned_syscall(SyscallKey::Write).ens)(
        args,
        mem,
        SHORT_WRITE_RET,
        mem,
        Seq::empty(),
        Seq::empty(),
        stk,
    ) by crush([
        pinned_syscall,
        plain_ens,
        mem_unchanged_outside,
        counterexample_write_args,
        SHORT_WRITE_RET,
        WRITE_REQ_LEN,
    ]);
    assert !(bad_write_ens())(
        args,
        mem,
        SHORT_WRITE_RET,
        mem,
        Seq::empty(),
        Seq::empty(),
        stk,
    ) by crush([bad_write_ens, plain_ens, counterexample_write_args, SHORT_WRITE_RET, WRITE_REQ_LEN]);
    by crush([weakens_syscall])
}

/// Entry point executing the adversarial `#[syscall]` postcondition-strengthening probe (`0` iff refused).
pub fn main() -> (code: u8) with World + Alloc + trap
    ensures code == 0u8
{
    let probe_code = run_syscall_weakening_ens_bad_probe();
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
