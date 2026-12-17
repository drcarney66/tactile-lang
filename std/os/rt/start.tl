//! Certified executable runtime entry point `std::os::rt::_start` (`std/os/rt/start.tl`).
//!
//! Implements `#[ffi("_start")] #[target(a64)] pub asm fn _start()`:
//! - Saves the System V initial stack pointer (`argc`, `argv`, `envp`) and aligns `sp` to 16 bytes;
//! - On Linux, invokes pinned `getrlimit(RLIMIT_STACK)` (`x8 = 163`) and compares `rlim_cur` against
//!   the image's embedded `stack_size(img)` (`__tl_requested_stack`), exiting with reserved status
//!   `125` (`pcb::top::LINUX_RLIMIT_SHORTFALL_EXIT_CODE`) if lower;
//! - Creates the static region token and installs the static `World` and `Alloc` handlers around
//!   `main` (whose refused `mmap` exits cleanly through `exit_oom()`), then forwards `main`'s `u8`
//!   exit status to `exit_group` (`x8 = 94`);
//! - Pairs `_start` with `start_entry` from `pcb::top`, discharging the entry-handoff theorem for
//!   `top_exe` and `exe_satisfies`.

use crate::alloc::alloc::{
    Alloc, mmap_alloc_bytes, mmap_dealloc_bytes, mmap_realloc_bytes, mmap_try_alloc_bytes,
    run_with_mmap_alloc,
};
use crate::os::exit::{EXIT_STACK_LIMIT, exit};
use crate::os::process::{RLIMIT_STACK, stack_rlimit_bytes};
use lang::bool::bool;
use lang::fnops::FnOnce;
use lang::ghost_num::Nat;
use lang::int::{u8, u64};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::world::{Start, World};
use pcb::corelang::trace::CoreTrace;
use pcb::corelang::val::Val;
use pcb::dialect::TrapCode;
use pcb::layout::isa::{Conv, Image, ObjOs, SymId};
use pcb::model::outcome::Outcome;
use pcb::top::{
    Contracts, ExeState, ExeStatus, ExeWorld, ExportSpec, LINUX_RLIMIT_SHORTFALL_EXIT_CODE,
    MachineSem, Slide, check_loadable_image, fn_certified, load, nat_inf_gt,
    resolve_image_trap_site, run_exe, stack_size, start_entry, start_routine_spec,
    val_to_main_exit_code,
};
use tcb::spec::abi::syscall::{SyscallKey, linux_syscall_nr};
use tcb::spec::obj::image::ObjArch as TcbArch;

// ---- Linux AArch64 `_start` architectural constants -------------------------------------------------

/// Linux AArch64 syscall number for `getrlimit` (`163`, matching `tcb/spec/abi/syscall.tl`).
pub const LINUX_A64_SYS_GETRLIMIT: u64 = 163u64;

/// Linux AArch64 syscall number for `exit_group` (`94`, matching `tcb/spec/abi/syscall.tl`).
pub const LINUX_A64_SYS_EXIT_GROUP: u64 = 94u64;

/// POSIX `RLIMIT_STACK` selector passed in `x0` to Linux `getrlimit` (`3`).
pub const LINUX_RLIMIT_STACK_ID: u64 = 3u64;

/// Required AArch64 AAPCS64 stack pointer alignment in bytes (`16`).
pub const A64_SP_ALIGN: u64 = 16u64;

// ---- Certified AArch64 entry point `#[ffi("_start")] pub asm fn _start` -----------------------------

/// Certified AArch64 Linux ELF64 executable entry point.
///
/// Entered directly by the Linux kernel at `img.entry` (`slide == 0`) with `sp` pointing to the
/// System V startup stack `[argc, argv..., 0, envp..., 0, auxv...]`. Checks `getrlimit(RLIMIT_STACK)`
/// against the image's embedded `__tl_requested_stack` (`stack_size(img)`), exits with status `125`
/// on shortfall, aligns `sp` to 16 bytes, initializes the static `World` and `Alloc` handlers around
/// `main`, and passes `main`'s exit byte to `exit_group`.
#[cfg(target_os = "linux")]
#[ffi("_start")]
#[target(a64)]
pub asm fn _start() -> ! with World + div + trap
    ensures false
{
    "mov x19, sp"
    "and x9, x19, #-16"
    "mov sp, x9"
    "sub sp, sp, #16"
    "mov x0, #3"
    "mov x1, sp"
    "mov x8, #163"
    "svc #0"
    "cbnz x0, 1f"
    "ldr x10, [sp]"
    "adrp x11, __tl_requested_stack"
    "ldr x11, [x11, :lo12:__tl_requested_stack]"
    "cmp x10, x11"
    "b.lo 1f"
    "add sp, sp, #16"
    "mov x0, x19"
    "bl __tl_rt_init_env"
    "bl __tl_rt_run_main"
    "and x0, x0, #255"
    "mov x8, #94"
    "svc #0"
    "1:"
    "mov x0, #125"
    "mov x8, #94"
    "svc #0"
}

// ---- Static handler installation around `main` ------------------------------------------------------

/// Portable Linux stack-limit pre-check mirroring `_start`'s `getrlimit(RLIMIT_STACK)` guard:
/// exits with `EXIT_STACK_LIMIT` (`125`) if `rlim_cur < requested_stack` or `getrlimit` fails.
pub fn check_linux_stack_limit(requested_stack: u64) with World
    ensures true
{
    match stack_rlimit_bytes() {
        Result::Ok(rlim_cur) => {
            if rlim_cur < requested_stack {
                exit(EXIT_STACK_LIMIT)
            }
        }
        Result::Err(_) => exit(EXIT_STACK_LIMIT),
    }
}

/// Runs a total, trap-free `main` body under `std::alloc::run_with_mmap_alloc` (whose refused
/// `mmap` exits cleanly via `exit_oom()`), converting its `Start` return value (`()` or `u8`) to
/// the process exit status byte.
pub fn run_main_static<R: Start, F: FnOnce() -> R with World + Alloc>(
    main_fn: F,
) -> (code: u8) with World
    requires main_fn.requires()
    ensures code <= 255u8
{
    let ret: R = run_with_mmap_alloc(|| main_fn());
    ret.exit_code()
}

/// Runs a general binary `main` body (`with World + Alloc + div + trap`) under the static `World`
/// and `mmap`-backed `Alloc` handlers installed by `_start`, converting its `Start` return value
/// to the process exit status byte.
pub fn run_main_entry<R: Start, F: FnOnce() -> R with World + Alloc + div + trap>(
    main_fn: F,
) -> (code: u8) with World + div + trap
    requires main_fn.requires()
    ensures code <= 255u8
{
    let ret: R = handle main_fn() with {
        Alloc::alloc_bytes(size, align) => {
            let (p, ghost t) = mmap_alloc_bytes(size, align);
            resume (p, ghost t)
        }
        Alloc::try_alloc_bytes(size, align) => {
            let res = mmap_try_alloc_bytes(size, align);
            resume res
        }
        Alloc::dealloc_bytes(ptr, tok, size, align) => {
            mmap_dealloc_bytes(ptr, ghost tok, size, align);
            resume
        }
        Alloc::realloc_bytes(ptr, tok, old_size, new_size, align) => {
            let (np, ghost nt) = mmap_realloc_bytes(ptr, ghost tok, old_size, new_size, align);
            resume (np, ghost nt)
        }
    };
    ret.exit_code()
}

// ---- Ghost specifications & `start_entry` certification laws (`pcb::top`) ---------------------------

/// Ghost predicate stating that host `rlimit_stack` satisfies `img.requested_stack`.
pub open(pub) ghost fn linux_rlimit_sufficient(rlimit_stack: Nat, requested_stack: Nat) -> bool {
    rlimit_stack >= requested_stack
}

/// Instantiates `pcb::top::start_entry` for `std::os::rt::_start`: from every world `w` keeping
/// `ext` and every `slide`, `load(img, slide, w)` succeeds with 16-byte-aligned `sp`, and every
/// run of `img` either stays running, excuses `Exhausted` only when `frame_need > stack_size(img)`,
/// never `Fault`s, exits `125` with an empty trace on Linux `RLIMIT_STACK` shortfall, exits with
/// `main`'s model result, or traps at a resolved `main_export.trap_map` site.
pub law rt_start_entry(
    m: MachineSem,
    conv: Conv,
    img: &Image,
    ext: &Contracts,
    main_sym: SymId,
    main_export: &ExportSpec,
)
    requires check_loadable_image(img)
    requires start_routine_spec(m, conv, img, ext.layouts, ext.num_tys, main_sym, main_export)
    requires (main_export.requires_pred)(Seq::empty(), Seq::empty())
    requires fn_certified(m, conv, img, main_sym, ext.layouts, ext.num_tys, ext, main_export)
    ensures forall w: ExeWorld, slide: Slide {
        w.keeps(ext) ==> exists s0: ExeState {
            load(img, slide, w) == Option::Some(s0)
                && (s0.sp % 16) == 0
                && forall n: Nat {
                    match run_exe(m, img, s0, w, n).status {
                        ExeStatus::Running => true,
                        ExeStatus::Exhausted => nat_inf_gt(main_export.frame_need, stack_size(img)),
                        ExeStatus::Fault => false,
                        ExeStatus::Returned => false,
                        ExeStatus::Exited(code) =>
                            (img.os == ObjOs::Linux
                                && w.rlimit_stack < img.requested_stack
                                && code == LINUX_RLIMIT_SHORTFALL_EXIT_CODE
                                && run_exe(m, img, s0, w, n).trace.len() == 0)
                            || exists ret_vals: Seq<Val>, ct: CoreTrace, k: Nat {
                                val_to_main_exit_code(ret_vals) == Option::Some(code)
                                    && (main_export.model)(w, Seq::empty(), Seq::empty())(k)
                                        == Option::Some(Outcome::Ok((ret_vals, ct)))
                                    && (main_export.ensures_pred)(
                                        Seq::empty(),
                                        Seq::empty(),
                                        ret_vals,
                                        ct,
                                    )
                            },
                        ExeStatus::Trapped(pc, imm16, x0) =>
                            exists tc: TrapCode, k: Nat {
                                resolve_image_trap_site(
                                    main_export.trap_map,
                                    slide.byte_offset(img),
                                    pc,
                                    imm16,
                                    x0,
                                ) == Option::Some(tc)
                                    && (main_export.model)(w, Seq::empty(), Seq::empty())(k)
                                        == Option::Some(Outcome::Trap(tc))
                            },
                    }
                }
        }
    }
{
    start_entry(m, conv, img, ext, main_sym, main_export);
    by crush
}

/// The Linux AArch64 syscall numbers encoded in `_start` (`163` and `94`) match `tcb/spec/abi/syscall.tl`.
pub law rt_start_syscalls_match_tcb()
    ensures linux_syscall_nr(TcbArch::A64, SyscallKey::Getrlimit) == Option::Some(LINUX_A64_SYS_GETRLIMIT)
    ensures linux_syscall_nr(TcbArch::A64, SyscallKey::ExitGroup) == Option::Some(LINUX_A64_SYS_EXIT_GROUP)
{
    by crush([linux_syscall_nr, LINUX_A64_SYS_GETRLIMIT, LINUX_A64_SYS_EXIT_GROUP])
}

/// `_start`'s shortfall exit code (`EXIT_STACK_LIMIT`) equals `LINUX_RLIMIT_SHORTFALL_EXIT_CODE` (`125`)
/// and its `RLIMIT_STACK` resource constant equals `RLIMIT_STACK` (`3`).
pub law rt_start_constants_consistent()
    ensures EXIT_STACK_LIMIT == LINUX_RLIMIT_SHORTFALL_EXIT_CODE
    ensures LINUX_RLIMIT_STACK_ID == (RLIMIT_STACK as u64)
{
    by simp([EXIT_STACK_LIMIT, LINUX_RLIMIT_SHORTFALL_EXIT_CODE, LINUX_RLIMIT_STACK_ID, RLIMIT_STACK])
}
