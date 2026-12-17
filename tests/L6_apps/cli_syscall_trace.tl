//! L6_apps: end-to-end CLI syscall application and release-model trace theorem over compiler-
//! generated `main::model`.

#![oracle(pass)]
#![run(0)]

use lang::ghost_num::Int;
use lang::int::{isize, u8, usize};
use lang::option::Option;
use lang::world::World;
use std::os::exit::{
    EXIT_SUCCESS, ExeOutcome, ExeTrace, ExeWorld, finishes, returns_with,
    returns_with_implies_finishes,
};
use std::os::io::{STDOUT, count_svc_events, sys_write};
use tcb::spec::abi::syscall::{SyscallKey, linux_syscall_nr};
use tcb::spec::obj::image::ObjArch;

/// Fixed 12-byte status banner written once to `STDOUT` by `emit_banner`.
pub const BANNER: &[u8; 12usize] = b"tactile: ok\n";

/// Issues exactly one pinned `"write"` syscall to `STDOUT` (`fd = 1`) carrying `BANNER`.
pub fn emit_banner() -> (written: isize) with World
    ensures (written as Int) <= 12
{
    sys_write(STDOUT.as_raw(), BANNER.as_slice())
}

/// Entry point installed inside `std::os::rt::_start`'s static `World` handler: writes `BANNER`
/// once to `STDOUT` and returns `EXIT_SUCCESS` (`0u8`).
pub fn main() -> (code: u8) with World
    ensures code == EXIT_SUCCESS
{
    let _written = emit_banner();
    EXIT_SUCCESS
}

/// Agreement between `main`'s model result and `#![run(0)]` across every `World` handler
/// (zero `main_law_waivers`).
pub law main_returns_run() with World
    ensures main() == 0u8
    by eval([main::body]);

/// Release-model law over `main::model`: any clean return `(w, t, 0)` witnesses `finishes` with
/// `ExeOutcome::Exit(0)`.
pub law main_model_exits_clean(w: ExeWorld, t: ExeTrace)
    requires returns_with(main::model, w, t, EXIT_SUCCESS)
    ensures finishes(main::model, w, ExeOutcome::Exit(EXIT_SUCCESS), t)
    by returns_with_implies_finishes(main::model, w, t, EXIT_SUCCESS);

/// Release-model law over `main::model`: every clean exit of `main` carries exit code `0`.
pub law main_model_only_exits_zero(w: ExeWorld, t: ExeTrace, code: u8)
    requires returns_with(main::model, w, t, code)
    ensures code == EXIT_SUCCESS
    by crush([main::body, returns_with, EXIT_SUCCESS]);

/// Release-model syscall trace law over `main::model`: every finished run issues exactly one
/// Linux AArch64 `write` (`SyscallKey::Write`, `svc` number `64`) event on `ExeTrace`.
pub law main_model_issues_one_write_svc(w: ExeWorld, t: ExeTrace)
    requires returns_with(main::model, w, t, EXIT_SUCCESS)
    ensures match linux_syscall_nr(ObjArch::A64, SyscallKey::Write) {
        Option::Some(nr) => count_svc_events(t, nr) == 1,
        Option::None => false,
    }
    by crush([main::body, emit_banner::body, linux_syscall_nr, count_svc_events, returns_with]);
