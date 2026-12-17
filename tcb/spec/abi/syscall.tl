//! Per-target syscall convention, pinned syscall contracts with ghost answer witnesses `g_e`,
//! `mmap` token-freshness, and `weakens_syscall` refinement (`tcb/spec/abi/syscall.tl`).

use crate::spec::abi::aapcs64::{A64_PC, A64_SP, A64_X0, A64_X8, AbiRegs};
use crate::spec::abi::import::{MemRange, fresh_token_range};
use crate::spec::abi::layout_wf::align_up_nat;
use crate::spec::abi::repr::{MemView, read_mem_slice};
use crate::spec::abi::sysv::{X64_R8, X64_R9, X64_R10, X64_R11, X64_RAX, X64_RCX, X64_RDI, X64_RDX, X64_RIP, X64_RSI};
use crate::spec::obj::image::{ObjArch, ObjOs};

/// Closed set of pinned syscall contract keys bound by `#[syscall("..")]`.
pub enum SyscallKey { Read, Write, Open, Openat, Close, Fstat, Mmap, Munmap, Getrlimit, ClockGettime, Getrandom, Exit, ExitGroup }
impl Eq for SyscallKey { open(pub) fn eq(&self, o: &SyscallKey) -> bool { match (self, o) { (SyscallKey::Read, SyscallKey::Read) | (SyscallKey::Write, SyscallKey::Write) | (SyscallKey::Open, SyscallKey::Open) | (SyscallKey::Openat, SyscallKey::Openat) | (SyscallKey::Close, SyscallKey::Close) | (SyscallKey::Fstat, SyscallKey::Fstat) | (SyscallKey::Mmap, SyscallKey::Mmap) | (SyscallKey::Munmap, SyscallKey::Munmap) | (SyscallKey::Getrlimit, SyscallKey::Getrlimit) | (SyscallKey::ClockGettime, SyscallKey::ClockGettime) | (SyscallKey::Getrandom, SyscallKey::Getrandom) | (SyscallKey::Exit, SyscallKey::Exit) | (SyscallKey::ExitGroup, SyscallKey::ExitGroup) => true, _ => false } } law eq_spec(a, b) by crush([Self::eq]); }
/// Six 64-bit register arguments passed to an OS system call (`x0..x5` on Linux A64; `rdi, rsi, rdx, r10, r8, r9` on Linux x64).
pub ghost struct SyscallArgs { pub a0: u64, pub a1: u64, pub a2: u64, pub a3: u64, pub a4: u64, pub a5: u64 }
/// Pinned Linux negative `-errno` threshold (`[-4095, -1]` in two's complement: `>= 0xffff_ffff_ffff_f001`).
pub const LINUX_ERRNO_MIN_U64: u64 = 0xffff_ffff_ffff_f001u64;
/// Two's-complement `-12` (`-ENOMEM`) used as `mmap`'s deterministic refusal witness.
pub const NEG_ENOMEM_U64: u64 = 0xffff_ffff_ffff_fff4u64;
/// Whether a Linux syscall return word `ret` encodes `-errno` (`-4095 ..= -1`).
pub open(pub) fn is_syscall_err(ret: u64) -> (err: bool) ensures err <==> (ret >= LINUX_ERRNO_MIN_U64) { ret >= LINUX_ERRNO_MIN_U64 }
/// Exact Linux kernel syscall number for `(arch, key)` (`None` for legacy `Open` on A64).
pub open(pub) fn linux_syscall_nr(arch: ObjArch, key: SyscallKey) -> (res: Option<u64>) ensures match res { Some(nr) => decode_linux_syscall_nr(arch, nr) == Some(key), None => arch == ObjArch::A64 && key == SyscallKey::Open } {
    match arch {
        ObjArch::A64 => match key { SyscallKey::Open => None, SyscallKey::Openat => Some(56u64), SyscallKey::Close => Some(57u64), SyscallKey::Read => Some(63u64), SyscallKey::Write => Some(64u64), SyscallKey::Fstat => Some(80u64), SyscallKey::Exit => Some(93u64), SyscallKey::ExitGroup => Some(94u64), SyscallKey::ClockGettime => Some(113u64), SyscallKey::Getrlimit => Some(163u64), SyscallKey::Munmap => Some(215u64), SyscallKey::Mmap => Some(222u64), SyscallKey::Getrandom => Some(278u64) },
        ObjArch::X64 => Some(match key { SyscallKey::Read => 0u64, SyscallKey::Write => 1u64, SyscallKey::Open => 2u64, SyscallKey::Close => 3u64, SyscallKey::Fstat => 5u64, SyscallKey::Mmap => 9u64, SyscallKey::Munmap => 11u64, SyscallKey::Exit => 60u64, SyscallKey::Getrlimit => 97u64, SyscallKey::ClockGettime => 228u64, SyscallKey::ExitGroup => 231u64, SyscallKey::Openat => 257u64, SyscallKey::Getrandom => 318u64 }),
    }
}
/// Decodes a Linux kernel syscall number `nr` back to its pinned `SyscallKey` (`None` if unpinned).
pub open(pub) fn decode_linux_syscall_nr(arch: ObjArch, nr: u64) -> (res: Option<SyscallKey>) ensures (arch == ObjArch::A64 && nr == 222u64) ==> res == Some(SyscallKey::Mmap) {
    match arch {
        ObjArch::A64 => match nr { 56u64 => Some(SyscallKey::Openat), 57u64 => Some(SyscallKey::Close), 63u64 => Some(SyscallKey::Read), 64u64 => Some(SyscallKey::Write), 80u64 => Some(SyscallKey::Fstat), 93u64 => Some(SyscallKey::Exit), 94u64 => Some(SyscallKey::ExitGroup), 113u64 => Some(SyscallKey::ClockGettime), 163u64 => Some(SyscallKey::Getrlimit), 215u64 => Some(SyscallKey::Munmap), 222u64 => Some(SyscallKey::Mmap), 278u64 => Some(SyscallKey::Getrandom), _ => None },
        ObjArch::X64 => match nr { 0u64 => Some(SyscallKey::Read), 1u64 => Some(SyscallKey::Write), 2u64 => Some(SyscallKey::Open), 3u64 => Some(SyscallKey::Close), 5u64 => Some(SyscallKey::Fstat), 9u64 => Some(SyscallKey::Mmap), 11u64 => Some(SyscallKey::Munmap), 60u64 => Some(SyscallKey::Exit), 97u64 => Some(SyscallKey::Getrlimit), 228u64 => Some(SyscallKey::ClockGettime), 231u64 => Some(SyscallKey::ExitGroup), 257u64 => Some(SyscallKey::Openat), 318u64 => Some(SyscallKey::Getrandom), _ => None },
    }
}
/// Extracts `(syscall_nr, SyscallArgs)` from `regs` under Linux's syscall convention (raw `svc` is forbidden on macOS).
pub open(pub) ghost fn extract_linux_syscall(arch: ObjArch, regs: AbiRegs) -> (out: (u64, SyscallArgs)) ensures (arch == ObjArch::A64) ==> out.0 == regs(A64_X8) {
    match arch { ObjArch::A64 => (regs(A64_X8), SyscallArgs { a0: regs(0), a1: regs(1), a2: regs(2), a3: regs(3), a4: regs(4), a5: regs(5) }), ObjArch::X64 => (regs(X64_RAX), SyscallArgs { a0: regs(X64_RDI), a1: regs(X64_RSI), a2: regs(X64_RDX), a3: regs(X64_R10), a4: regs(X64_R8), a5: regs(X64_R9) }) }
}
/// Checks Linux kernel register preservation across one non-exiting `svc #0` (`A64`) or `syscall` (`X64`).
pub open(pub) ghost fn linux_syscall_regs_ok(arch: ObjArch, os: ObjOs, pre_regs: AbiRegs, post_regs: AbiRegs, ret: u64, insn_len: u64) -> (ok: bool) ensures ok ==> os == ObjOs::Linux {
    os == ObjOs::Linux && match arch {
        ObjArch::A64 => post_regs(A64_X0) == ret && post_regs(A64_SP) == pre_regs(A64_SP) && (post_regs(A64_PC) as Nat) == (pre_regs(A64_PC) as Nat) + (insn_len as Nat) && forall r in 1..31 { post_regs(r) == pre_regs(r) },
        ObjArch::X64 => post_regs(X64_RAX) == ret && (post_regs(X64_RIP) as Nat) == (pre_regs(X64_RIP) as Nat) + (insn_len as Nat) && forall r in 1..16 { (r == X64_RCX || r == X64_R11) || post_regs(r) == pre_regs(r) },
    }
}
/// Memory framing helper: `post` agrees with `pre` at every address outside `[buf, buf + written)`.
pub open(pub) ghost fn mem_unchanged_outside(pre: MemView, post: MemView, buf: u64, written: Nat) -> Prop { forall addr: u64 { !((buf as Nat) <= (addr as Nat) && (addr as Nat) < (buf as Nat) + written) ==> post(addr) == pre(addr) } }
/// Postcondition type shared by all pinned syscalls (`(args, pre, ret, post, live_tokens, img_segs, stack_region)`).
pub ghost type SyscallEns = ghost fn(SyscallArgs, MemView, u64, MemView, Seq<MemRange>, Seq<MemRange>, MemRange) -> Prop;
/// Lifts a token-independent postcondition `(args, pre, ret, post) -> Prop` into `SyscallEns`.
pub open(pub) ghost fn plain_ens(f: ghost fn(SyscallArgs, MemView, u64, MemView) -> Prop) -> (out: SyscallEns) ensures forall a: SyscallArgs, pre: MemView, r: u64, post: MemView, l: Seq<MemRange>, im: Seq<MemRange>, s: MemRange { out(a, pre, r, post, l, im, s) <==> f(a, pre, r, post) } { move |a: SyscallArgs, pre: MemView, r: u64, post: MemView, _l: Seq<MemRange>, _i: Seq<MemRange>, _s: MemRange| -> Prop { f(a, pre, r, post) } }
/// Postcondition for fixed-size out-pointer syscalls (`fstat`, `getrlimit`, `clock_gettime`).
pub open(pub) ghost fn fixed_buf_ens(pre: MemView, post: MemView, ret: u64, ptr: u64, sz: Nat) -> Prop { if is_syscall_err(ret) { mem_unchanged_outside(pre, post, 0u64, 0) } else { ret == 0u64 && read_mem_slice(post, ptr, sz).is_some() && mem_unchanged_outside(pre, post, ptr, sz) } }
/// Postcondition for variable-length buffer fill syscalls (`read`, `getrandom`).
pub open(pub) ghost fn slice_buf_ens(pre: MemView, post: MemView, ret: u64, ptr: u64, cap: u64) -> Prop { if is_syscall_err(ret) { mem_unchanged_outside(pre, post, 0u64, 0) } else { ret <= cap && read_mem_slice(post, ptr, ret as Nat).is_some() && mem_unchanged_outside(pre, post, ptr, ret as Nat) } }
/// Pinned contract of one system call, pairing its specification with ghost answer witness `g_e`.
pub ghost struct SyscallContract { pub key: SyscallKey, pub terminates: bool, pub returns_token: bool, pub req: ghost fn(SyscallArgs, MemView) -> Prop, pub ens: SyscallEns, pub g_e: ghost fn(SyscallArgs, MemView) -> (u64, MemView) }
/// Closed table of pinned syscall contracts (`read`, `write`, `open`, `openat`, `close`, `fstat`, `mmap`, `munmap`, `getrlimit`, `clock_gettime`, `getrandom`, `exit`, `exit_group`).
pub open(pub) ghost fn pinned_syscall(key: SyscallKey) -> (c: SyscallContract) ensures c.key == key && (c.returns_token <==> (key == SyscallKey::Mmap)) {
    let (zero_w, nomem_w) = (|_a: SyscallArgs, pre: MemView| -> (u64, MemView) { (0u64, pre) }, |_a: SyscallArgs, pre: MemView| -> (u64, MemView) { (NEG_ENOMEM_U64, pre) });
    match key {
        SyscallKey::Read => SyscallContract { key, terminates: false, returns_token: false, g_e: zero_w, req: |a: SyscallArgs, pre: MemView| -> Prop { (a.a2 as Int) <= (i64::MAX as Int) && read_mem_slice(pre, a.a1, a.a2 as Nat).is_some() }, ens: plain_ens(|a: SyscallArgs, pre: MemView, r: u64, post: MemView| -> Prop { slice_buf_ens(pre, post, r, a.a1, a.a2) }) },
        SyscallKey::Write => SyscallContract { key, terminates: false, returns_token: false, req: |a: SyscallArgs, pre: MemView| -> Prop { (a.a2 as Int) <= (i64::MAX as Int) && read_mem_slice(pre, a.a1, a.a2 as Nat).is_some() }, ens: plain_ens(|a: SyscallArgs, pre: MemView, r: u64, post: MemView| -> Prop { (is_syscall_err(r) || r <= a.a2) && mem_unchanged_outside(pre, post, 0u64, 0) }), g_e: |a: SyscallArgs, pre: MemView| -> (u64, MemView) { (a.a2, pre) } },
        SyscallKey::Open => SyscallContract { key, terminates: false, returns_token: false, req: |a: SyscallArgs, pre: MemView| -> Prop { pre(a.a0).is_some() }, ens: plain_ens(|_a: SyscallArgs, pre: MemView, r: u64, post: MemView| -> Prop { (is_syscall_err(r) || (r as Int) <= (i32::MAX as Int)) && mem_unchanged_outside(pre, post, 0u64, 0) }), g_e: |_a: SyscallArgs, pre: MemView| -> (u64, MemView) { (3u64, pre) } },
        SyscallKey::Openat => SyscallContract { key, terminates: false, returns_token: false, req: |a: SyscallArgs, pre: MemView| -> Prop { pre(a.a1).is_some() }, ens: plain_ens(|_a: SyscallArgs, pre: MemView, r: u64, post: MemView| -> Prop { (is_syscall_err(r) || (r as Int) <= (i32::MAX as Int)) && mem_unchanged_outside(pre, post, 0u64, 0) }), g_e: |_a: SyscallArgs, pre: MemView| -> (u64, MemView) { (3u64, pre) } },
        SyscallKey::Close => SyscallContract { key, terminates: false, returns_token: false, g_e: zero_w, req: |_a: SyscallArgs, _pre: MemView| -> Prop { true }, ens: plain_ens(|_a: SyscallArgs, pre: MemView, r: u64, post: MemView| -> Prop { (r == 0u64 || is_syscall_err(r)) && mem_unchanged_outside(pre, post, 0u64, 0) }) },
        SyscallKey::Fstat => SyscallContract { key, terminates: false, returns_token: false, g_e: zero_w, req: |a: SyscallArgs, pre: MemView| -> Prop { read_mem_slice(pre, a.a1, 144).is_some() }, ens: plain_ens(|a: SyscallArgs, pre: MemView, r: u64, post: MemView| -> Prop { fixed_buf_ens(pre, post, r, a.a1, 144) }) },
        SyscallKey::Mmap => SyscallContract { key, terminates: false, returns_token: true, g_e: nomem_w, req: |a: SyscallArgs, _pre: MemView| -> Prop { a.a0 == 0u64 && a.a1 > 0u64 && ((a.a2 & 4u64) == 0u64) }, ens: |a: SyscallArgs, pre: MemView, r: u64, post: MemView, live: Seq<MemRange>, img_segs: Seq<MemRange>, stk: MemRange| -> Prop { let mlen = align_up_nat(a.a1 as Nat, 4096); if is_syscall_err(r) { mem_unchanged_outside(pre, post, 0u64, 0) } else { ((r & 0xfffu64) == 0u64) && mlen <= (u64::MAX as Nat) && fresh_token_range(MemRange { base: r, len: u64::narrow(mlen) }, live, img_segs, stk) && read_mem_slice(post, r, mlen).is_some() && mem_unchanged_outside(pre, post, r, mlen) } } },
        SyscallKey::Munmap => SyscallContract { key, terminates: false, returns_token: false, g_e: nomem_w, req: |a: SyscallArgs, _pre: MemView| -> Prop { ((a.a0 & 0xfffu64) == 0u64) && a.a1 > 0u64 }, ens: plain_ens(|a: SyscallArgs, pre: MemView, r: u64, post: MemView| -> Prop { let ulen = align_up_nat(a.a1 as Nat, 4096); if is_syscall_err(r) { mem_unchanged_outside(pre, post, 0u64, 0) } else { r == 0u64 && (a.a0 as Nat) + ulen <= (u64::MAX as Nat) + 1 && mem_unchanged_outside(pre, post, a.a0, ulen) && forall off: Nat { off < ulen ==> post(u64::narrow((a.a0 as Nat) + off)).is_none() } } }) },
        SyscallKey::Getrlimit | SyscallKey::ClockGettime => SyscallContract { key, terminates: false, returns_token: false, g_e: zero_w, req: |a: SyscallArgs, pre: MemView| -> Prop { ((a.a1 & 7u64) == 0u64) && read_mem_slice(pre, a.a1, 16).is_some() }, ens: plain_ens(|a: SyscallArgs, pre: MemView, r: u64, post: MemView| -> Prop { fixed_buf_ens(pre, post, r, a.a1, 16) }) },
        SyscallKey::Getrandom => SyscallContract { key, terminates: false, returns_token: false, g_e: zero_w, req: |a: SyscallArgs, pre: MemView| -> Prop { read_mem_slice(pre, a.a0, a.a1 as Nat).is_some() }, ens: plain_ens(|a: SyscallArgs, pre: MemView, r: u64, post: MemView| -> Prop { slice_buf_ens(pre, post, r, a.a0, a.a1) }) },
        SyscallKey::Exit | SyscallKey::ExitGroup => SyscallContract { key, terminates: true, returns_token: false, g_e: zero_w, req: |_a: SyscallArgs, _pre: MemView| -> Prop { true }, ens: plain_ens(|_a: SyscallArgs, _pre: MemView, _r: u64, _post: MemView| -> Prop { false }) },
    }
}
/// Kernel-checked `#[syscall("..")]` refinement.
pub open(pub) ghost fn weakens_syscall(key: SyscallKey, std_req: ghost fn(SyscallArgs, MemView) -> Prop, std_ens: SyscallEns) -> Prop {
    let pin = pinned_syscall(key);
    forall args: SyscallArgs, pre: MemView { std_req(args, pre) ==> ((pin.req)(args, pre) && forall ret: u64, post: MemView, live: Seq<MemRange>, img_segs: Seq<MemRange>, stk: MemRange { (pin.ens)(args, pre, ret, post, live, img_segs, stk) ==> std_ens(args, pre, ret, post, live, img_segs, stk) }) }
}
/// Every pinned syscall contract trivially refines itself under `weakens_syscall`.
pub law weakens_syscall_refl(key: SyscallKey) ensures weakens_syscall(key, pinned_syscall(key).req, pinned_syscall(key).ens) by crush([weakens_syscall]);
/// `mmap` is marked `returns_token` and enforces `fresh_token_range` on every non-error return.
pub law mmap_enforces_token_freshness(args: SyscallArgs, pre: MemView, ret: u64, post: MemView, live: Seq<MemRange>, img_segs: Seq<MemRange>, stk: MemRange) requires !is_syscall_err(ret) && (pinned_syscall(SyscallKey::Mmap).ens)(args, pre, ret, post, live, img_segs, stk) ensures align_up_nat(args.a1 as Nat, 4096) <= (u64::MAX as Nat) && fresh_token_range(MemRange { base: ret, len: u64::narrow(align_up_nat(args.a1 as Nat, 4096)) }, live, img_segs, stk) by crush([pinned_syscall]);
