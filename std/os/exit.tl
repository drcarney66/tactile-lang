//! Process termination, OOM exit, pinned `exit`/`exit_group` syscall bindings, and release-model
//! ghost re-exports (`std/os/exit.tl`).
//!
//! Binds the pinned `tcb/spec/abi/syscall` termination contracts (`"exit"` and `"exit_group"`) by
//! refinement (`weakens_syscall`).
//! Also re-exports the ghost release-law vocabulary (`MainModel`, `CoreTrace`, `ExeWorld`,
//! `ExeTrace`, `ExeOutcome`, `returns_with`, `traps_with`, `finishes`) so release laws over
//! compiler-generated `main::model` speak directly in the terms.

use lang::int::{i32, u8, u16, u64};
use lang::ghost_num::Prop;
use lang::seq::Seq;
use lang::trap::{TrapKind, trap};
use lang::world::World;
use tactics_api::attrs::simp;
use tcb::spec::abi::import::MemRange;
use tcb::spec::abi::repr::MemView;
use tcb::spec::abi::syscall::{SyscallArgs, SyscallKey, pinned_syscall, weakens_syscall};

pub use pcb::corelang::trace::CoreTrace;
pub use pcb::top::{
    ExeOutcome, ExeStatus, ExeTrace, ExeWorld, ImageTrapSite, LINUX_RLIMIT_SHORTFALL_EXIT_CODE,
    MainModel, Slide, WorldEvent, finishes, returns_with, traps_with,
};

// ---- Standard exit status codes ---------------------------------------------------------------------

/// Conventional exit status indicating successful completion (`0`).
pub const EXIT_SUCCESS: u8 = 0u8;

/// Conventional exit status indicating general failure (`1`).
pub const EXIT_FAILURE: u8 = 1u8;

/// Reserved exit status returned by `std::os::rt::_start` on Linux when `RLIMIT_STACK` is below
/// `stack_size(img)` (`125`, matching `pcb::top::LINUX_RLIMIT_SHORTFALL_EXIT_CODE`).
pub const EXIT_STACK_LIMIT: u8 = 125u8;

/// Exit status emitted by `exit_oom()` when the static `Alloc` handler receives a refused `mmap`.
pub const EXIT_OOM: u8 = 137u8;

/// Fixed `TrapKind::Abort` payload emitted by `abort_process()`.
pub const ABORT_TRAP_CODE: u16 = 0xffffu16;

// ---- Pinned `#[syscall("..")]` termination bindings (`tcb/spec/abi/syscall.tl`) ---------------------

/// Terminates the calling thread with exit status `status & 0xff` via pinned `"exit"` (`SyscallKey::Exit`).
///
/// Never returns; its contract refines `pinned_syscall(SyscallKey::Exit)` identically.
#[syscall("exit")]
pub fn sys_exit(status: i32) -> ! with World
    ensures false;

/// Terminates the entire process group with exit status `status & 0xff` via pinned `"exit_group"`
/// (`SyscallKey::ExitGroup`).
///
/// Never returns; its contract refines `pinned_syscall(SyscallKey::ExitGroup)` identically.
#[syscall("exit_group")]
pub fn sys_exit_group(status: i32) -> ! with World
    ensures false;

// ---- High-level termination functions ---------------------------------------------------------------

/// Terminates the current process cleanly with 8-bit exit status `code` (`ExeOutcome::Exit(code)`).
///
/// Does not unwind or run remaining destructors; flush buffered output before calling `exit`.
pub fn exit(code: u8) -> ! with World
    ensures false
{
    sys_exit_group(code as i32)
}

/// Terminates only the calling OS thread with 8-bit exit status `code` (`SyscallKey::Exit`).
pub fn exit_thread(code: u8) -> ! with World
    ensures false
{
    sys_exit(code as i32)
}

/// Terminates the process on allocator exhaustion (`EXIT_OOM = 137`).
///
/// Installed as the out-of-memory terminal branch inside `std::os::rt::_start`'s static `Alloc`
/// handler so OOM appears explicitly as a clean `ExeOutcome::Exit(EXIT_OOM)` branch in `main::model`
/// and `exe_satisfies`.
pub fn exit_oom() -> ! with World
    ensures false
{
    exit(EXIT_OOM)
}

/// Terminates the process when Linux `getrlimit(RLIMIT_STACK)` is below the image's requested stack
/// (`EXIT_STACK_LIMIT = 125`).
pub fn exit_stack_limit() -> ! with World
    ensures false
{
    exit(EXIT_STACK_LIMIT)
}

/// Aborts execution immediately via a hardware trap (`TrapKind::Abort(ABORT_TRAP_CODE)`).
///
/// Unlike `exit`, `abort_process` produces `ExeOutcome::Trap` rather than `ExeOutcome::Exit` and
/// therefore requires `trap` in the caller's effect row.
pub fn abort_process() -> ! with trap
    ensures false
{
    trap(TrapKind::Abort(ABORT_TRAP_CODE))
}

// ---- Ghost syscall refinement specifications & laws -------------------------------------------------

/// Precondition of `sys_exit` and `sys_exit_group` at the `SyscallArgs` boundary.
pub open(pub) ghost fn exit_syscall_req(_args: SyscallArgs, _pre: MemView) -> Prop {
    true
}

/// Postcondition of `sys_exit` and `sys_exit_group` at the `SyscallArgs` boundary (never returns).
pub open(pub) ghost fn exit_syscall_ens(
    _args: SyscallArgs,
    _pre: MemView,
    _ret: u64,
    _post: MemView,
    _live: Seq<MemRange>,
    _img: Seq<MemRange>,
    _stk: MemRange,
) -> Prop {
    false
}

/// `sys_exit` refines `tcb::spec::abi::syscall::pinned_syscall(SyscallKey::Exit)`.
pub law sys_exit_weakens_pinned()
    ensures weakens_syscall(SyscallKey::Exit, exit_syscall_req, exit_syscall_ens)
    by crush([weakens_syscall, pinned_syscall, exit_syscall_req, exit_syscall_ens]);

/// `sys_exit_group` refines `tcb::spec::abi::syscall::pinned_syscall(SyscallKey::ExitGroup)`.
pub law sys_exit_group_weakens_pinned()
    ensures weakens_syscall(SyscallKey::ExitGroup, exit_syscall_req, exit_syscall_ens)
    by crush([weakens_syscall, pinned_syscall, exit_syscall_req, exit_syscall_ens]);

/// `EXIT_STACK_LIMIT` agrees with the kernel-pinned `LINUX_RLIMIT_SHORTFALL_EXIT_CODE` (`125`).
#[simp]
pub law exit_stack_limit_matches_kernel()
    ensures EXIT_STACK_LIMIT == LINUX_RLIMIT_SHORTFALL_EXIT_CODE
    by simp([EXIT_STACK_LIMIT, LINUX_RLIMIT_SHORTFALL_EXIT_CODE]);

/// Clean exit (`returns_with(m, w, t, code)`) implies `finishes(m, w, ExeOutcome::Exit(code), t)`.
pub law returns_with_implies_finishes(m: MainModel, w: ExeWorld, t: ExeTrace, code: u8)
    requires returns_with(m, w, t, code)
    ensures finishes(m, w, ExeOutcome::Exit(code), t)
    by crush([returns_with::body, finishes::body]);
