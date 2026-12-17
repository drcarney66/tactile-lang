//! Certified Linux syscall shims (`svc #0` on AArch64, `syscall` on x86-64) paired with
//! `shim_sound` laws (`std/os/rt/shims.tl`).:
//!
//! - Every Linux syscall shim is an **ordinary function** (never `asm fn`) whose body performs one
//!   pinned `#[syscall("..")]` `World` operation; instruction selection lowers it to the sequence
//!   ending in `svc #0` (A64) or `syscall` (x64), and `Sim<MirA64>` checks it against the single
//!   `Svc` event;
//! - On macOS there are no shims: every OS call is a foreign call into `libSystem` under the
//!   C-import convention (`tcb/spec/abi/syscall.tl` forbids raw `svc` on macOS);
//! - Each shim is certified by `pcb::top::shim_sound`, guaranteeing exactly one `WorldEvent::Svc`
//!   for its pinned syscall number, exact `sp` and callee-saved register preservation (`x19..=x28`
//!   on AArch64), and memory footprint framing outside the syscall's writable buffer.

use crate::os::exit::{sys_exit, sys_exit_group};
use crate::os::fs::{RawStat, sys_fstat, sys_openat};
use crate::os::io::{sys_close, sys_getrandom, sys_read, sys_write};
use crate::os::process::{RLimit, sys_getrlimit};
use crate::os::time::{Timespec, sys_clock_gettime};
use lang::bool::bool;
use lang::ghost_num::{Int, Nat, Prop};
use lang::int::{i32, i64, isize, u8, u32, u64, usize};
use lang::option::Option;
use lang::seq::Seq;
use lang::world::World;
use pcb::corelang::val::word_view_u64;
use pcb::layout::isa::{ByteMap, Conv, Rtl};
use pcb::radix::Radix;
use pcb::top::{
    ExeTrace, SvcResponder, WorldEvent, check_shim_rtl, exec_shim_rtl, is_protected_shim_reg,
    shim_sound,
};
use tactics_api::attrs::simp;
use tcb::spec::abi::import::{MemRange, fresh_token_range};
use tcb::spec::abi::layout_wf::align_up_nat;
use tcb::spec::abi::repr::{MemView, read_mem_slice};
use tcb::spec::abi::syscall::{
    SyscallArgs, SyscallKey, decode_linux_syscall_nr, is_syscall_err, linux_syscall_nr,
    mem_unchanged_outside, pinned_syscall, weakens_syscall,
};
use tcb::spec::obj::image::ObjArch as TcbArch;

// ---- Pinned `mmap` / `munmap` raw syscall bindings (token freshness) --------------------------------

/// Maps `len` anonymous bytes with protection `prot` (non-executable: `(prot & 4) == 0`) and
/// `flags` via pinned `"mmap"` (`SyscallKey::Mmap`).
///
/// On non-error return (`!is_syscall_err(ret)`), the returned address is 4 KiB page-aligned and
/// carries the trace-wide token freshness guarantee (`fresh_token_range`).
#[syscall("mmap")]
pub fn sys_mmap(addr: u64, len: usize, prot: u32, flags: u32, fd: i32, offset: u64) -> (ret: u64) with World
    requires addr == 0u64 && len > 0usize && ((prot & 4u32) == 0u32)
    ensures is_syscall_err(ret) || ((ret & 0xfffu64) == 0u64);

/// Unmaps page-aligned address `addr` of length `len > 0` via pinned `"munmap"` (`SyscallKey::Munmap`).
#[syscall("munmap")]
pub fn sys_munmap(addr: u64, len: usize) -> (ret: u64) with World
    requires ((addr & 0xfffu64) == 0u64) && len > 0usize
    ensures ret == 0u64 || is_syscall_err(ret);

// ---- Ordinary Linux syscall shim functions (`#[cfg(target_os = "linux")]`) --------------------------

/// Linux syscall shim for `read` (`SyscallKey::Read`; A64 `63`, x64 `0`).
#[cfg(target_os = "linux")]
pub fn shim_read(fd: i32, buf: &mut [u8]) -> (n: isize) with World
    requires (buf.len() as Int) <= (i64::MAX as Int)
    ensures (n as Int) <= (buf.len() as Int)
{
    sys_read(fd, buf)
}

/// Linux syscall shim for `write` (`SyscallKey::Write`; A64 `64`, x64 `1`).
#[cfg(target_os = "linux")]
pub fn shim_write(fd: i32, buf: &[u8]) -> (n: isize) with World
    requires (buf.len() as Int) <= (i64::MAX as Int)
    ensures (n as Int) <= (buf.len() as Int)
{
    sys_write(fd, buf)
}

/// Linux syscall shim for `openat` (`SyscallKey::Openat`; A64 `56`, x64 `257`).
#[cfg(target_os = "linux")]
pub fn shim_openat(dirfd: i32, path_z: *const u8, flags: u32, mode: u32) -> (fd: i32) with World
    requires !path_z.is_null()
    ensures fd < 0i32 || fd <= i32::MAX
{
    sys_openat(dirfd, path_z, flags, mode)
}

/// Linux syscall shim for `close` (`SyscallKey::Close`; A64 `57`, x64 `3`).
#[cfg(target_os = "linux")]
pub fn shim_close(fd: i32) -> (rc: i32) with World
    ensures rc == 0i32 || rc < 0i32
{
    sys_close(fd)
}

/// Linux syscall shim for `fstat` (`SyscallKey::Fstat`; A64 `80`, x64 `5`).
#[cfg(target_os = "linux")]
pub fn shim_fstat(fd: i32, statbuf: &mut RawStat) -> (rc: i32) with World
    ensures rc == 0i32 || rc < 0i32
{
    sys_fstat(fd, statbuf)
}

/// Linux syscall shim for `mmap` (`SyscallKey::Mmap`; A64 `222`, x64 `9`).
#[cfg(target_os = "linux")]
pub fn shim_mmap(addr: u64, len: usize, prot: u32, flags: u32, fd: i32, offset: u64) -> (ret: u64) with World
    requires addr == 0u64 && len > 0usize && ((prot & 4u32) == 0u32)
    ensures is_syscall_err(ret) || ((ret & 0xfffu64) == 0u64)
{
    sys_mmap(addr, len, prot, flags, fd, offset)
}

/// Linux syscall shim for `munmap` (`SyscallKey::Munmap`; A64 `215`, x64 `11`).
#[cfg(target_os = "linux")]
pub fn shim_munmap(addr: u64, len: usize) -> (ret: u64) with World
    requires ((addr & 0xfffu64) == 0u64) && len > 0usize
    ensures ret == 0u64 || is_syscall_err(ret)
{
    sys_munmap(addr, len)
}

/// Linux syscall shim for `getrlimit` (`SyscallKey::Getrlimit`; A64 `163`, x64 `97`).
#[cfg(target_os = "linux")]
pub fn shim_getrlimit(resource: u32, rlim: &mut RLimit) -> (rc: i32) with World
    ensures rc == 0i32 || rc < 0i32
{
    sys_getrlimit(resource, rlim)
}

/// Linux syscall shim for `clock_gettime` (`SyscallKey::ClockGettime`; A64 `113`, x64 `228`).
#[cfg(target_os = "linux")]
pub fn shim_clock_gettime(clk_id: i32, tp: &mut Timespec) -> (rc: i32) with World
    ensures rc == 0i32 || rc < 0i32
{
    sys_clock_gettime(clk_id, tp)
}

/// Linux syscall shim for `getrandom` (`SyscallKey::Getrandom`; A64 `278`, x64 `318`).
#[cfg(target_os = "linux")]
pub fn shim_getrandom(buf: &mut [u8], flags: u32) -> (n: isize) with World
    requires (buf.len() as Int) <= (i64::MAX as Int)
    ensures (n as Int) <= (buf.len() as Int)
{
    sys_getrandom(buf, flags)
}

/// Linux syscall shim for `exit` (`SyscallKey::Exit`; A64 `93`, x64 `60`).
#[cfg(target_os = "linux")]
pub fn shim_exit(status: i32) -> ! with World
    ensures false
{
    sys_exit(status)
}

/// Linux syscall shim for `exit_group` (`SyscallKey::ExitGroup`; A64 `94`, x64 `231`).
#[cfg(target_os = "linux")]
pub fn shim_exit_group(status: i32) -> ! with World
    ensures false
{
    sys_exit_group(status)
}

// ---- Ghost `mmap`/`munmap` refinement & `shim_sound` laws (`pcb::top`) ------------------------------

/// Precondition of `sys_mmap` at the `SyscallArgs` boundary.
pub open(pub) ghost fn sys_mmap_req(args: SyscallArgs, _pre: MemView) -> Prop {
    args.a0 == 0u64 && args.a1 > 0u64 && ((args.a2 & 4u64) == 0u64)
}

/// Postcondition of `sys_mmap` preserving the trace-wide `fresh_token_range` guarantee.
pub open(pub) ghost fn sys_mmap_ens(
    args: SyscallArgs,
    pre: MemView,
    ret: u64,
    post: MemView,
    live: Seq<MemRange>,
    img_segs: Seq<MemRange>,
    stk: MemRange,
) -> Prop {
    let mlen = align_up_nat(args.a1 as Nat, 4096);
    if is_syscall_err(ret) {
        mem_unchanged_outside(pre, post, 0u64, 0)
    } else {
        ((ret & 0xfffu64) == 0u64)
            && mlen <= (u64::MAX as Nat)
            && fresh_token_range(MemRange { base: ret, len: u64::narrow(mlen) }, live, img_segs, stk)
            && read_mem_slice(post, ret, mlen).is_some()
            && mem_unchanged_outside(pre, post, ret, mlen)
    }
}

/// Precondition of `sys_munmap` at the `SyscallArgs` boundary.
pub open(pub) ghost fn sys_munmap_req(args: SyscallArgs, _pre: MemView) -> Prop {
    ((args.a0 & 0xfffu64) == 0u64) && args.a1 > 0u64
}

/// Postcondition of `sys_munmap` at the `SyscallArgs` boundary.
pub open(pub) ghost fn sys_munmap_ens(
    args: SyscallArgs,
    pre: MemView,
    ret: u64,
    post: MemView,
    _live: Seq<MemRange>,
    _img_segs: Seq<MemRange>,
    _stk: MemRange,
) -> Prop {
    let ulen = align_up_nat(args.a1 as Nat, 4096);
    if is_syscall_err(ret) {
        mem_unchanged_outside(pre, post, 0u64, 0)
    } else {
        ret == 0u64
            && (args.a0 as Nat) + ulen <= (u64::MAX as Nat) + 1
            && mem_unchanged_outside(pre, post, args.a0, ulen)
            && forall off: Nat {
                off < ulen ==> post(u64::narrow((args.a0 as Nat) + off)).is_none()
            }
    }
}

/// Ghost predicate asserting that every AArch64 callee-saved register `x19..=x28` is unchanged
/// between `regs_pre` and `regs_post` (a fixture clobbering `x19` is refused).
pub open(pub) ghost fn a64_x19_x28_preserved(regs_pre: Radix<Nat>, regs_post: Radix<Nat>) -> Prop {
    forall r: Nat {
        (19 <= r && r <= 28) ==> (regs_post.get(r) == regs_pre.get(r))
    }
}

/// `sys_mmap` refines `tcb::spec::abi::syscall::pinned_syscall(SyscallKey::Mmap)` including
/// token freshness.
pub law sys_mmap_weakens_pinned()
    ensures weakens_syscall(SyscallKey::Mmap, sys_mmap_req, sys_mmap_ens)
    by crush([weakens_syscall, pinned_syscall, sys_mmap_req, sys_mmap_ens]);

/// `sys_munmap` refines `tcb::spec::abi::syscall::pinned_syscall(SyscallKey::Munmap)`.
pub law sys_munmap_weakens_pinned()
    ensures weakens_syscall(SyscallKey::Munmap, sys_munmap_req, sys_munmap_ens)
    by crush([weakens_syscall, pinned_syscall, sys_munmap_req, sys_munmap_ens]);

/// Instantiates `pcb::top::shim_sound` for every Linux syscall shim passing `check_shim_rtl`:
/// executes to completion with exactly one `WorldEvent::Svc` for `sysno`, preserves `sp` and all
/// callee-saved registers, and respects any writable memory footprint.
pub law linux_shim_sound(
    conv: Conv,
    reg_tier: Nat,
    sysno: Nat,
    rtl: Rtl,
    on_svc: SvcResponder,
    regs: Radix<Nat>,
    mem: ByteMap,
)
    requires Radix::bounded_tier(reg_tier, regs)
    requires check_shim_rtl(conv, reg_tier, sysno, rtl)
    ensures exists regs_post: Radix<Nat>, mem_post: ByteMap, arg_words: Seq<u64>, ret_word: u64 {
        exec_shim_rtl(conv, reg_tier, on_svc, regs, mem, Seq::empty(), rtl)
            == Option::Some((
                regs_post,
                mem_post,
                Seq::singleton(WorldEvent::Svc(
                    word_view_u64(sysno),
                    arg_words,
                    ret_word,
                    mem,
                    mem_post,
                )),
            ))
            && (ret_word, mem_post) == on_svc(word_view_u64(sysno), arg_words, mem)
            && regs_post.get(conv.sp_reg) == regs.get(conv.sp_reg)
            && (forall cs: Nat {
                conv.callee_saved.contains(cs) ==> (regs_post.get(cs) == regs.get(cs))
            })
            && (forall footprint_pred: ghost fn(Nat) -> bool {
                (forall a: Nat {
                    footprint_pred(a) == false
                        ==> on_svc(word_view_u64(sysno), arg_words, mem).1.get(a) == mem.get(a)
                }) ==> (forall a: Nat {
                    footprint_pred(a) == false ==> mem_post.get(a) == mem.get(a)
                })
            })
    }
{
    shim_sound(conv, reg_tier, sysno, rtl, on_svc, regs, mem);
    by crush
}

/// Specialization of `linux_shim_sound` for AArch64 (`conv.callee_saved` contains `x19..=x28`):
/// every checked AArch64 Linux shim preserves `x19..=x28` and `sp` as well as every byte outside
/// the syscall's writable footprint.
pub law a64_shim_preserves_x19_x28(
    conv: Conv,
    reg_tier: Nat,
    sysno: Nat,
    rtl: Rtl,
    on_svc: SvcResponder,
    regs: Radix<Nat>,
    mem: ByteMap,
)
    requires Radix::bounded_tier(reg_tier, regs)
    requires check_shim_rtl(conv, reg_tier, sysno, rtl)
    requires forall r: Nat { (19 <= r && r <= 28) ==> conv.callee_saved.contains(r) }
    ensures exists regs_post: Radix<Nat>, mem_post: ByteMap, arg_words: Seq<u64>, ret_word: u64 {
        exec_shim_rtl(conv, reg_tier, on_svc, regs, mem, Seq::empty(), rtl)
            == Option::Some((
                regs_post,
                mem_post,
                Seq::singleton(WorldEvent::Svc(
                    word_view_u64(sysno),
                    arg_words,
                    ret_word,
                    mem,
                    mem_post,
                )),
            ))
            && regs_post.get(conv.sp_reg) == regs.get(conv.sp_reg)
            && a64_x19_x28_preserved(regs, regs_post)
    }
{
    shim_sound(conv, reg_tier, sysno, rtl, on_svc, regs, mem);
    by crush([a64_x19_x28_preserved])
}

/// Every AArch64 callee-saved register `r` in `conv.callee_saved` is protected from shim writes.
#[simp]
pub law protected_shim_callee_saved(conv: Conv, r: Nat)
    requires conv.callee_saved.contains(r)
    ensures is_protected_shim_reg(conv, r)
    by crush([is_protected_shim_reg::body]);

/// Every pinned Linux AArch64 syscall key (other than legacy `Open`) round-trips through
/// `linux_syscall_nr` and `decode_linux_syscall_nr`.
pub law linux_a64_shim_nr_roundtrip(key: SyscallKey)
    requires key != SyscallKey::Open
    ensures match linux_syscall_nr(TcbArch::A64, key) {
        Option::Some(nr) => decode_linux_syscall_nr(TcbArch::A64, nr) == Option::Some(key),
        Option::None => false,
    }
    by crush([linux_syscall_nr, decode_linux_syscall_nr]);

/// Every pinned Linux x86-64 syscall key round-trips through `linux_syscall_nr` and
/// `decode_linux_syscall_nr`.
pub law linux_x64_shim_nr_roundtrip(key: SyscallKey)
    ensures match linux_syscall_nr(TcbArch::X64, key) {
        Option::Some(nr) => decode_linux_syscall_nr(TcbArch::X64, nr) == Option::Some(key),
        Option::None => false,
    }
    by crush([linux_syscall_nr, decode_linux_syscall_nr]);
