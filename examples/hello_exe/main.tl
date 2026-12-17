//! End-to-end certified executable (`examples/hello_exe/main.tl`).
//!
//! Demonstrates:
//! - A total, trap-free `pub fn main() -> (code: u8) with World + Alloc` wrapped at link time by
//!   `std::os::rt::_start` (`#[ffi("_start")]`, which installs the static `World` and `Alloc`
//!   handlers and checks Linux `RLIMIT_STACK`);
//! - Writing a greeting to `STDOUT` through `std::os::io::write` (backed by pinned
//!   `#[syscall("write")] pub fn sys_write`);
//! - A release predicate `hello_release_ok(t: ExeTrace, out: ExeOutcome) -> bool` and release laws
//!   over compiler-generated `main::model`, connecting to `pcb::top::exe_satisfies` and
//!   `pcb::top::ext_satisfiable` (zero traps, zero `STDERR` writes, exit code in
//!   `{EXIT_SUCCESS, EXIT_FAILURE, EXIT_OOM, EXIT_STACK_LIMIT}`).

use lang::bool::bool;
use lang::ghost_num::{Int, Prop};
use lang::int::{i32, i64, u8, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::world::World;
use pcb::blk::syntax::ExternId;
use pcb::corelang::trace::Oracle;
use pcb::layout::data::wf_layout;
use pcb::layout::isa::Image;
use pcb::top::{
    Contracts, FrameTable, ImportContract, MachineSem, exe_satisfies, ext_satisfiable,
    ext_satisfiable_of_answers,
};
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::os::exit::{
    EXIT_FAILURE, EXIT_OOM, EXIT_STACK_LIMIT, EXIT_SUCCESS, ExeOutcome, ExeTrace, ExeWorld,
    MainModel, WorldEvent, finishes, returns_with, returns_with_implies_finishes,
    sys_exit_group_weakens_pinned,
};
use std::os::io::{EPIPE, Fd, OsError, STDERR, STDOUT, sys_write_weakens_pinned, write};
use tcb::spec::abi::syscall::{SyscallKey, linux_syscall_nr};
use tcb::spec::obj::image::ObjArch;

/// Writes all bytes of `bytes` to `fd` in a total, trap-free loop (`decreases bytes.len() - off`).
///
/// Unlike `std::os::io::write_all` (which retries `EINTR` indefinitely under `div`), this helper
/// returns `Err(e)` on any error or zero-byte write so every continuing iteration strictly advances
/// `off` and `main` remains free of `div` and `trap`.
pub open fn write_bounded(fd: Fd, bytes: &[u8]) -> (r: Result<usize, OsError>) with World
    requires (bytes.len() as Int) <= (i64::MAX as Int)
    ensures match r {
        Result::Ok(n) => n == bytes.len(),
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    let mut off: usize = 0usize;
    while off < bytes.len()
        invariant off <= bytes.len()
        decreases bytes.len() - off
    {
        match write(fd, bytes.sub_slice(off, bytes.len())) {
            Result::Ok(0usize) => return Result::Err(OsError::from_errno(EPIPE)),
            Result::Ok(n) => {
                off += n;
            }
            Result::Err(e) => return Result::Err(e),
        }
    }
    Result::Ok(off)
}

/// Entry point wrapped by `std::os::rt::_start` (`#[ffi("_start")]`) with static `World` and
/// `Alloc` handlers.
///
/// Allocates `"hello, tactile!\n"`, writes it to `STDOUT` via `#[syscall("write")]`, and returns
/// `EXIT_SUCCESS` (`0`) on complete write or `EXIT_FAILURE` (`1`) if the OS refuses the write.
pub fn main() -> (code: u8) with World + Alloc
    ensures code == EXIT_SUCCESS || code == EXIT_FAILURE
{
    let msg = String::from_str("hello, tactile!\n");
    match write_bounded(STDOUT, msg.as_bytes()) {
        Result::Ok(_) => EXIT_SUCCESS,
        Result::Err(_) => EXIT_FAILURE,
    }
}

// ---- Machine-Level Release Predicate & Laws ---------------------------------------------------------

/// Checks whether a machine `WorldEvent` is a `write` syscall targeting `STDERR` (`fd == 2`).
pub open(pub) ghost fn is_stderr_write_event(ev: WorldEvent) -> bool {
    match ev {
        WorldEvent::Svc(nr, args, _ret, _pre, _post) => {
            let is_write = linux_syscall_nr(ObjArch::A64, SyscallKey::Write) == Option::Some(nr)
                || linux_syscall_nr(ObjArch::X64, SyscallKey::Write) == Option::Some(nr);
            is_write
                && args.len() > 0
                && (args.index_at(0) as Int) == (STDERR.as_raw() as Int)
        }
        WorldEvent::ExtCall(_eid, _sym, _args, _rets, _pre, _post) => false,
    }
}

/// Holds iff no `WorldEvent` in `t` writes to `STDERR`.
pub open(pub) ghost fn trace_quiet_stderr(t: ExeTrace) -> bool
    decreases t.len()
{
    if t.len() == 0 {
        true
    } else {
        !is_stderr_write_event(t.index_at(0))
            && trace_quiet_stderr(t.subrange(1, t.len()))
    }
}

/// Checks that `out` is a clean exit with one of the four permitted process exit codes:
/// `EXIT_SUCCESS` (`0`), `EXIT_FAILURE` (`1`), `EXIT_OOM` (`137`), or Linux `EXIT_STACK_LIMIT` (`125`).
pub open(pub) ghost fn is_permitted_exit(out: ExeOutcome) -> bool {
    match out {
        ExeOutcome::Exit(code) => {
            code == EXIT_SUCCESS
                || code == EXIT_FAILURE
                || code == EXIT_OOM
                || code == EXIT_STACK_LIMIT
        }
        ExeOutcome::Trap(_pc, _imm, _x0) => false,
    }
}

/// End-to-end release predicate `P(t, out)` proved for `exe_satisfies(m, img, ext, frames, P)`:
/// every finished execution exits cleanly (never traps) with a permitted exit status and writes
/// nothing to `STDERR`.
pub open(pub) ghost fn hello_release_ok(t: ExeTrace, out: ExeOutcome) -> Prop {
    trace_quiet_stderr(t) && is_permitted_exit(out)
}

/// Generic release predicate over a `MainModel`: every finished run satisfies `hello_release_ok`.
pub open(pub) ghost fn model_satisfies_release(m: MainModel) -> Prop {
    forall w: ExeWorld, out: ExeOutcome, t: ExeTrace {
        finishes(m, w, out, t) ==> hello_release_ok(t, out)
    }
}

/// Release law over compiler-generated `main::model` (`MainModel`):
/// every finished run of `main::model` in any host world `w` satisfies `hello_release_ok`.
pub law main_model_release_law()
    ensures model_satisfies_release(main::model)
    by crush([
        model_satisfies_release,
        main::body,
        write_bounded,
        hello_release_ok,
        trace_quiet_stderr,
        is_stderr_write_event,
        is_permitted_exit,
        finishes::body,
    ]);

/// Clean-exit trace law: whenever `main::model` exits with `EXIT_SUCCESS`, `STDERR` stays untouched.
pub law main_clean_exit_quiet_stderr(w: ExeWorld, t: ExeTrace)
    requires returns_with(main::model, w, t, EXIT_SUCCESS)
    ensures trace_quiet_stderr(t)
{
    returns_with_implies_finishes(main::model, w, t, EXIT_SUCCESS);
    main_model_release_law();
    by crush([model_satisfies_release, hello_release_ok])
}

/// Witnesses that `hello_exe`'s syscall contracts (`write`, `exit_group`) refine the pinned
/// syscalls and are jointly satisfiable (`ext_satisfiable(ext)`), pairing with `exe_satisfies`
/// produced by `pcb::top::top_exe` at release link time.
pub law hello_release_contracts_satisfiable<Wo: Oracle>(
    ext: &Contracts,
    oracle_keeps: ghost fn(Contracts) -> Prop,
)
    requires !ext.allows_threads
    requires wf_layout(ext.layouts, ext.num_tys)
    requires ext.imports.all(
        |_eid: ExternId, ic: ImportContract| !ic.returns_token || ic.has_freshness,
    )
    requires oracle_keeps(*ext)
    ensures ext_satisfiable(ext)
{
    sys_write_weakens_pinned();
    sys_exit_group_weakens_pinned();
    ext_satisfiable_of_answers::<Wo>(ext, oracle_keeps);
    by crush
}

/// States the release-level binary safety statement transported from `main_model_release_law` via
/// `pcb::top::top_exe`: every finished machine run of `img` satisfies
/// `hello_release_ok`.
pub open(pub) ghost fn hello_exe_release_statement(
    m: MachineSem,
    img: &Image,
    ext: &Contracts,
    frames: &FrameTable,
) -> Prop {
    exe_satisfies(m, img, ext, frames, hello_release_ok) && ext_satisfiable(ext)
}
