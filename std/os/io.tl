//! File descriptors, `OsError`, pinned `read`/`write`/`close`/`getrandom` syscalls, and formatted
//! console I/O (`std/os/io.tl`).
//!
//! Binds the pinned `tcb/spec/abi/syscall` I/O contracts (`"read"`, `"write"`, `"close"`,
//! `"getrandom"`) by refinement (`weakens_syscall`).
//! All trait implementations inside `std` are written by hand without `#[derive]`.

use crate::alloc::alloc::Alloc;
use crate::alloc::string::String;
use crate::clone::Clone;
use crate::cmp::View;
use crate::fmt::{Arguments, Debug, Display, FmtError, Write};
use crate::hash::{Hash, Hasher};
use crate::os::exit::{ExeTrace, WorldEvent};
use crate::str::is_valid_utf8;
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::ghost_num::{Int, Nat, Prop};
use lang::int::{i32, i64, isize, u8, u32, u64, usize};
use lang::ordering::Ordering;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use lang::world::World;
use tactics_api::attrs::simp;
use tcb::spec::abi::import::MemRange;
use tcb::spec::abi::repr::{MemView, read_mem_slice};
use tcb::spec::abi::syscall::{
    LINUX_ERRNO_MIN_U64, SyscallArgs, SyscallKey, is_syscall_err, mem_unchanged_outside,
    pinned_syscall, slice_buf_ens, weakens_syscall,
};

// ---- Standard POSIX errno constants -----------------------------------------------------------------

/// POSIX `EPERM` (`1`): operation not permitted.
pub const EPERM: i32 = 1i32;
/// POSIX `ENOENT` (`2`): no such file or directory.
pub const ENOENT: i32 = 2i32;
/// POSIX `EINTR` (`4`): interrupted system call.
pub const EINTR: i32 = 4i32;
/// POSIX `EIO` (`5`): low-level I/O error.
pub const EIO: i32 = 5i32;
/// POSIX `EBADF` (`9`): bad file descriptor.
pub const EBADF: i32 = 9i32;
/// POSIX `EAGAIN` (`11`): resource temporarily unavailable / would block.
pub const EAGAIN: i32 = 11i32;
/// POSIX `ENOMEM` (`12`): cannot allocate memory.
pub const ENOMEM: i32 = 12i32;
/// POSIX `EACCES` (`13`): permission denied.
pub const EACCES: i32 = 13i32;
/// POSIX `EEXIST` (`17`): file exists.
pub const EEXIST: i32 = 17i32;
/// POSIX `EINVAL` (`22`): invalid argument.
pub const EINVAL: i32 = 22i32;
/// POSIX `EPIPE` (`32`): broken pipe.
pub const EPIPE: i32 = 32i32;
/// POSIX `ENOSYS` (`38`): function not implemented.
pub const ENOSYS: i32 = 38i32;
/// POSIX `ETIMEDOUT` (`110`): connection or operation timed out.
pub const ETIMEDOUT: i32 = 110i32;

// ---- File descriptor (`Fd`) -------------------------------------------------------------------------

/// Non-negative POSIX operating-system file descriptor (`cli_program.tl`).
pub struct Fd {
    raw: i32,
} invariant {
    self.raw >= 0i32
}

/// Standard input file descriptor (`0`).
pub const STDIN: Fd = Fd { raw: 0i32 };

/// Standard output file descriptor (`1`).
pub const STDOUT: Fd = Fd { raw: 1i32 };

/// Standard error file descriptor (`2`).
pub const STDERR: Fd = Fd { raw: 2i32 };

impl Copy for Fd {
    open fn copy(&self) -> (r: Fd)
        ensures r == *self
    {
        Fd { raw: self.raw }
    }
}

impl Clone for Fd {
    open fn clone(&self) -> (c: Fd)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for Fd {
    open fn eq(&self, other: &Fd) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.raw == other.raw
    }
    law eq_spec(a, b) by crush([Fd::eq]);
}

impl Ord for Fd {
    open fn cmp(&self, other: &Fd) -> (ord: Ordering)
        ensures ord == self.as_raw().cmp(&other.as_raw())
    {
        self.raw.cmp(&other.raw)
    }
    law cmp_eq(a, b) by crush([Fd::cmp]);
    law cmp_antisym(a, b) by crush([Fd::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([Fd::cmp]);
}

impl Hash for Fd {
    open fn hash<H: Hasher>(&self, state: H) -> H {
        state.write_i32(self.raw)
    }
}

impl Display for Fd {
    ghost fn display_text(&self) -> Seq<u8> {
        self.raw.display_text()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        Display::fmt(&self.raw, f)
    }
}

impl Debug for Fd {
    ghost fn debug_text(&self) -> Seq<u8> {
        "Fd(".view() ++ self.raw.display_text() ++ ")".view()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str("Fd(")?;
        Display::fmt(&self.raw, f)?;
        f.write_char(')')
    }
}

impl Fd {
    /// Wraps a non-negative raw OS file descriptor into `Fd`.
    pub open fn from_raw(raw: i32) -> (fd: Fd)
        requires raw >= 0i32
        ensures fd.as_raw() == raw
    {
        Fd { raw }
    }

    /// Extracts the underlying non-negative OS file descriptor integer.
    pub open fn as_raw(&self) -> (raw: i32)
        ensures raw >= 0i32
    {
        self.raw
    }
}

// ---- `OsErrorKind` and `OsError` --------------------------------------------------------------------

/// Coarse platform-independent classification of an `OsError`.
pub enum OsErrorKind {
    /// Entry or path does not exist (`ENOENT`).
    NotFound,
    /// Caller lacks required permissions (`EPERM`, `EACCES`).
    PermissionDenied,
    /// Target already exists (`EEXIST`).
    AlreadyExists,
    /// Non-blocking operation would block (`EAGAIN`).
    WouldBlock,
    /// Invalid argument or bad descriptor (`EINVAL`, `EBADF`).
    InvalidInput,
    /// Syscall was interrupted by a signal (`EINTR`).
    Interrupted,
    /// Write to a pipe or socket with no reader (`EPIPE`).
    BrokenPipe,
    /// Kernel refused memory allocation (`ENOMEM`).
    OutOfMemory,
    /// Operation exceeded its deadline (`ETIMEDOUT`).
    TimedOut,
    /// Input stream reached end-of-file before the requested byte count was read.
    UnexpectedEof,
    /// Operation is unsupported on this OS or filesystem (`ENOSYS`).
    Unsupported,
    /// Any other positive POSIX `errno` value.
    Other,
}

impl Copy for OsErrorKind {
    open(pub) fn copy(&self) -> (r: OsErrorKind)
        ensures r == *self
    {
        match self {
            OsErrorKind::NotFound => OsErrorKind::NotFound,
            OsErrorKind::PermissionDenied => OsErrorKind::PermissionDenied,
            OsErrorKind::AlreadyExists => OsErrorKind::AlreadyExists,
            OsErrorKind::WouldBlock => OsErrorKind::WouldBlock,
            OsErrorKind::InvalidInput => OsErrorKind::InvalidInput,
            OsErrorKind::Interrupted => OsErrorKind::Interrupted,
            OsErrorKind::BrokenPipe => OsErrorKind::BrokenPipe,
            OsErrorKind::OutOfMemory => OsErrorKind::OutOfMemory,
            OsErrorKind::TimedOut => OsErrorKind::TimedOut,
            OsErrorKind::UnexpectedEof => OsErrorKind::UnexpectedEof,
            OsErrorKind::Unsupported => OsErrorKind::Unsupported,
            OsErrorKind::Other => OsErrorKind::Other,
        }
    }
}

impl Clone for OsErrorKind {
    open(pub) fn clone(&self) -> (c: OsErrorKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for OsErrorKind {
    open(pub) fn eq(&self, other: &OsErrorKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (OsErrorKind::NotFound, OsErrorKind::NotFound)
            | (OsErrorKind::PermissionDenied, OsErrorKind::PermissionDenied)
            | (OsErrorKind::AlreadyExists, OsErrorKind::AlreadyExists)
            | (OsErrorKind::WouldBlock, OsErrorKind::WouldBlock)
            | (OsErrorKind::InvalidInput, OsErrorKind::InvalidInput)
            | (OsErrorKind::Interrupted, OsErrorKind::Interrupted)
            | (OsErrorKind::BrokenPipe, OsErrorKind::BrokenPipe)
            | (OsErrorKind::OutOfMemory, OsErrorKind::OutOfMemory)
            | (OsErrorKind::TimedOut, OsErrorKind::TimedOut)
            | (OsErrorKind::UnexpectedEof, OsErrorKind::UnexpectedEof)
            | (OsErrorKind::Unsupported, OsErrorKind::Unsupported)
            | (OsErrorKind::Other, OsErrorKind::Other) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([OsErrorKind::eq]);
}

/// Positive OS error code returned by a failed syscall or I/O operation.
pub struct OsError {
    errno: i32,
} invariant {
    self.errno > 0i32
}

impl Copy for OsError {
    open fn copy(&self) -> (r: OsError)
        ensures r == *self
    {
        OsError { errno: self.errno }
    }
}

impl Clone for OsError {
    open fn clone(&self) -> (c: OsError)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for OsError {
    open fn eq(&self, other: &OsError) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.errno == other.errno
    }
    law eq_spec(a, b) by crush([OsError::eq]);
}

impl Ord for OsError {
    open fn cmp(&self, other: &OsError) -> (ord: Ordering)
        ensures ord == self.raw_errno().cmp(&other.raw_errno())
    {
        self.errno.cmp(&other.errno)
    }
    law cmp_eq(a, b) by crush([OsError::cmp]);
    law cmp_antisym(a, b) by crush([OsError::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([OsError::cmp]);
}

impl Hash for OsError {
    open fn hash<H: Hasher>(&self, state: H) -> H {
        state.write_i32(self.errno)
    }
}

impl Display for OsError {
    ghost fn display_text(&self) -> Seq<u8> {
        "os error ".view() ++ self.errno.display_text()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str("os error ")?;
        Display::fmt(&self.errno, f)
    }
}

impl Debug for OsError {
    ghost fn debug_text(&self) -> Seq<u8> {
        "OsError(".view() ++ self.errno.display_text() ++ ")".view()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str("OsError(")?;
        Display::fmt(&self.errno, f)?;
        f.write_char(')')
    }
}

impl OsError {
    /// Constructs an `OsError` from a strictly positive POSIX `errno`.
    pub open fn from_errno(errno: i32) -> (e: OsError)
        requires errno > 0i32
        ensures e.raw_errno() == errno
    {
        OsError { errno }
    }

    /// Decodes a Linux `-errno` syscall return word (`ret >= LINUX_ERRNO_MIN_U64`) into `OsError`.
    pub open fn from_syscall_ret(ret: u64) -> (e: OsError)
        requires is_syscall_err(ret)
        ensures 1i32 <= e.raw_errno() && e.raw_errno() <= 4095i32
        ensures (e.raw_errno() as Int) == (2.pow(64)) - (ret as Int)
    {
        let neg: u64 = 0u64.wrapping_sub(ret);
        OsError { errno: i32::narrow(neg) }
    }

    /// Decodes a negative signed syscall return (`rc < 0 && rc >= -4095`) into `OsError`.
    pub open fn from_neg_i32(rc: i32) -> (e: OsError)
        requires rc < 0i32 && rc >= -4095i32
        ensures e.raw_errno() == -rc
    {
        OsError { errno: -rc }
    }

    /// Decodes a negative `isize` syscall return (`n < 0 && n >= -4095`) into `OsError`.
    pub open fn from_neg_isize(n: isize) -> (e: OsError)
        requires n < 0isize && n >= -4095isize
        ensures (e.raw_errno() as Int) == -(n as Int)
    {
        OsError { errno: i32::narrow(-n) }
    }

    /// Returns the underlying positive POSIX `errno`.
    pub open fn raw_errno(&self) -> (code: i32)
        ensures code > 0i32
    {
        self.errno
    }

    /// Classifies `self` into a coarse `OsErrorKind`.
    pub open fn kind(&self) -> OsErrorKind {
        match self.errno {
            ENOENT => OsErrorKind::NotFound,
            EPERM | EACCES => OsErrorKind::PermissionDenied,
            EEXIST => OsErrorKind::AlreadyExists,
            EAGAIN => OsErrorKind::WouldBlock,
            EINVAL | EBADF => OsErrorKind::InvalidInput,
            EINTR => OsErrorKind::Interrupted,
            EPIPE => OsErrorKind::BrokenPipe,
            ENOMEM => OsErrorKind::OutOfMemory,
            ETIMEDOUT => OsErrorKind::TimedOut,
            ENOSYS => OsErrorKind::Unsupported,
            _ => OsErrorKind::Other,
        }
    }

    /// Whether `self` represents an interrupted syscall (`EINTR`).
    pub open fn is_interrupted(&self) -> (ok: bool)
        ensures ok <==> (self.raw_errno() == EINTR)
    {
        self.errno == EINTR
    }
}

// ---- Pinned `#[syscall("..")]` I/O bindings (`tcb/spec/abi/syscall.tl`) -----------------------------

/// Reads up to `buf.len()` bytes from raw descriptor `fd` into `buf` (`SyscallKey::Read`).
///
/// Refines `tcb/spec/abi/syscall::pinned_syscall(SyscallKey::Read)`: returns a negative `-errno`
/// on failure or `0 <= n <= buf.len()` bytes written into `buf`.
#[syscall("read")]
pub fn sys_read(fd: i32, buf: &mut [u8]) -> (n: isize) with World
    requires (buf.len() as Int) <= (i64::MAX as Int)
    ensures (n as Int) <= (buf.len() as Int);

/// Writes up to `buf.len()` bytes from `buf` to raw descriptor `fd` (`SyscallKey::Write`).
///
/// Refines `tcb/spec/abi/syscall::pinned_syscall(SyscallKey::Write)`: returns a negative `-errno`
/// on failure or `0 <= n <= buf.len()` bytes accepted by the kernel.
#[syscall("write")]
pub fn sys_write(fd: i32, buf: &[u8]) -> (n: isize) with World
    requires (buf.len() as Int) <= (i64::MAX as Int)
    ensures (n as Int) <= (buf.len() as Int);

/// Closes raw descriptor `fd` (`SyscallKey::Close`).
///
/// Refines `tcb/spec/abi/syscall::pinned_syscall(SyscallKey::Close)`: returns `0` on success or a
/// negative `-errno` on failure.
#[syscall("close")]
pub fn sys_close(fd: i32) -> (rc: i32) with World
    ensures rc == 0i32 || rc < 0i32;

/// Fills up to `buf.len()` bytes of `buf` with cryptographic randomness from the OS CSPRNG
/// (`SyscallKey::Getrandom`).
///
/// Refines `tcb/spec/abi/syscall::pinned_syscall(SyscallKey::Getrandom)`.
#[syscall("getrandom")]
pub fn sys_getrandom(buf: &mut [u8], flags: u32) -> (n: isize) with World
    requires (buf.len() as Int) <= (i64::MAX as Int)
    ensures (n as Int) <= (buf.len() as Int);

// ---- Safe descriptor and formatted console I/O ------------------------------------------------------

/// Reads up to `buf.len()` bytes from `fd` into `buf`, returning the byte count read (`0` at EOF).
pub fn read(fd: Fd, buf: &mut [u8]) -> (r: Result<usize, OsError>) with World
    requires (buf.len() as Int) <= (i64::MAX as Int)
    ensures match r {
        Result::Ok(n) => n <= buf.len(),
        Result::Err(_) => true,
    }
{
    let n = sys_read(fd.as_raw(), buf);
    if n < 0isize {
        if n >= -4095isize {
            Result::Err(OsError::from_neg_isize(n))
        } else {
            Result::Err(OsError::from_errno(EIO))
        }
    } else {
        Result::Ok(usize::narrow(n))
    }
}

/// Writes up to `buf.len()` bytes from `buf` to `fd`, returning the byte count written.
pub fn write(fd: Fd, buf: &[u8]) -> (r: Result<usize, OsError>) with World
    requires (buf.len() as Int) <= (i64::MAX as Int)
    ensures match r {
        Result::Ok(n) => n <= buf.len(),
        Result::Err(_) => true,
    }
{
    let n = sys_write(fd.as_raw(), buf);
    if n < 0isize {
        if n >= -4095isize {
            Result::Err(OsError::from_neg_isize(n))
        } else {
            Result::Err(OsError::from_errno(EIO))
        }
    } else {
        Result::Ok(usize::narrow(n))
    }
}

/// Closes open file descriptor `fd`.
pub fn close(fd: Fd) -> (r: Result<(), OsError>) with World
    ensures match r {
        Result::Ok(()) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    let rc = sys_close(fd.as_raw());
    if rc == 0i32 {
        Result::Ok(())
    } else if rc >= -4095i32 {
        Result::Err(OsError::from_neg_i32(rc))
    } else {
        Result::Err(OsError::from_errno(EIO))
    }
}

/// Writes all of `bytes` to `fd`, retrying partial writes and `EINTR`.
///
/// Fails with `OsError::from_errno(EPIPE)` if the kernel reports a zero-byte write on non-empty input.
pub fn write_all(fd: Fd, bytes: &[u8]) -> (r: Result<(), OsError>) with World + div
    requires (bytes.len() as Int) <= (i64::MAX as Int)
    ensures match r {
        Result::Ok(()) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    let mut off: usize = 0usize;
    while off < bytes.len()
        invariant off <= bytes.len()
    {
        match write(fd, bytes.sub_slice(off, bytes.len())) {
            Result::Ok(0usize) => return Result::Err(OsError::from_errno(EPIPE)),
            Result::Ok(n) => off += n,
            Result::Err(e) => {
                if e.is_interrupted() {
                    continue;
                }
                return Result::Err(e);
            }
        }
    }
    Result::Ok(())
}

/// Fills the entire slice `buf` from `fd`, retrying partial reads and `EINTR`.
///
/// Returns `Result::Err(OsError::from_errno(EIO))` on premature end-of-file before `buf.len()` bytes.
pub fn read_exact(fd: Fd, buf: &mut [u8]) -> (r: Result<(), OsError>) with World + div
    requires (buf.len() as Int) <= (i64::MAX as Int)
    ensures match r {
        Result::Ok(()) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    let total = buf.len();
    let mut off: usize = 0usize;
    while off < total
        invariant off <= total && buf.len() == total
    {
        let step: Result<usize, OsError> = buf.split_at_mut(off, |_done, rem| read(fd, rem));
        match step {
            Result::Ok(0usize) => return Result::Err(OsError::from_errno(EIO)),
            Result::Ok(n) => off += n,
            Result::Err(e) => {
                if e.is_interrupted() {
                    continue;
                }
                return Result::Err(e);
            }
        }
    }
    Result::Ok(())
}

/// Fills up to `buf.len()` bytes of `buf` from the OS CSPRNG (`getrandom`).
pub fn fill_random(buf: &mut [u8]) -> (r: Result<usize, OsError>) with World
    requires (buf.len() as Int) <= (i64::MAX as Int)
    ensures match r {
        Result::Ok(n) => n <= buf.len(),
        Result::Err(_) => true,
    }
{
    let n = sys_getrandom(buf, 0u32);
    if n < 0isize {
        if n >= -4095isize {
            Result::Err(OsError::from_neg_isize(n))
        } else {
            Result::Err(OsError::from_errno(EIO))
        }
    } else {
        Result::Ok(usize::narrow(n))
    }
}

/// Writes UTF-8 slice `s` completely to `STDOUT` without heap allocation.
pub fn write_str_stdout(s: &str) -> (r: Result<(), OsError>) with World + div
    requires (s.len() as Int) <= (i64::MAX as Int)
    ensures match r {
        Result::Ok(()) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    write_all(STDOUT, s.as_bytes())
}

/// Writes UTF-8 slice `s` completely to `STDERR` without heap allocation.
pub fn write_str_stderr(s: &str) -> (r: Result<(), OsError>) with World + div
    requires (s.len() as Int) <= (i64::MAX as Int)
    ensures match r {
        Result::Ok(()) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    write_all(STDERR, s.as_bytes())
}

/// Formats `args` (`f".."`) and writes all rendered UTF-8 bytes to `STDOUT`.
pub fn print(args: Arguments) -> (r: Result<(), OsError>) with World + Alloc + div
    requires is_valid_utf8(args.text())
    ensures match r {
        Result::Ok(()) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    let s = String::from_fmt(args);
    write_all(STDOUT, s.as_bytes())
}

/// Formats `args` (`f".."`) followed by `'\n'` and writes all bytes to `STDOUT`.
pub fn println(args: Arguments) -> (r: Result<(), OsError>) with World + Alloc + div
    requires is_valid_utf8(args.text())
    ensures match r {
        Result::Ok(()) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    let mut s = String::from_fmt(args);
    s.push('\n');
    write_all(STDOUT, s.as_bytes())
}

/// Formats `args` (`f".."`) and writes all rendered UTF-8 bytes to `STDERR`.
pub fn eprint(args: Arguments) -> (r: Result<(), OsError>) with World + Alloc + div
    requires is_valid_utf8(args.text())
    ensures match r {
        Result::Ok(()) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    let s = String::from_fmt(args);
    write_all(STDERR, s.as_bytes())
}

/// Formats `args` (`f".."`) followed by `'\n'` and writes all bytes to `STDERR`.
pub fn eprintln(args: Arguments) -> (r: Result<(), OsError>) with World + Alloc + div
    requires is_valid_utf8(args.text())
    ensures match r {
        Result::Ok(()) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    let mut s = String::from_fmt(args);
    s.push('\n');
    write_all(STDERR, s.as_bytes())
}

// ---- Ghost trace helpers and syscall refinement laws ------------------------------------------------

/// Extracts the number of `WorldEvent::Svc` events in machine trace `t` matching syscall number `sysno`.
pub open(pub) ghost fn count_svc_events(t: ExeTrace, sysno: u64) -> Nat
    decreases t.len()
{
    if t.len() == 0 {
        0
    } else {
        let rest = count_svc_events(t.subrange(1, t.len()), sysno);
        match t.index_at(0) {
            WorldEvent::Svc(nr, _args, _ret, _pre, _post) => {
                if nr == sysno { 1 + rest } else { rest }
            }
            WorldEvent::ExtCall(_eid, _sym, _args, _rets, _pre, _post) => rest,
        }
    }
}

/// Precondition of `sys_write` at the `SyscallArgs` boundary.
pub open(pub) ghost fn sys_write_req(args: SyscallArgs, pre: MemView) -> Prop {
    (args.a2 as Int) <= (i64::MAX as Int) && read_mem_slice(pre, args.a1, args.a2 as Nat).is_some()
}

/// Postcondition of `sys_write` at the `SyscallArgs` boundary (weakened refinement of `SyscallKey::Write`).
pub open(pub) ghost fn sys_write_ens(
    args: SyscallArgs,
    pre: MemView,
    ret: u64,
    post: MemView,
    _live: Seq<MemRange>,
    _img: Seq<MemRange>,
    _stk: MemRange,
) -> Prop {
    (is_syscall_err(ret) || ret <= args.a2) && mem_unchanged_outside(pre, post, 0u64, 0)
}

/// Precondition of `sys_read` at the `SyscallArgs` boundary.
pub open(pub) ghost fn sys_read_req(args: SyscallArgs, pre: MemView) -> Prop {
    (args.a2 as Int) <= (i64::MAX as Int) && read_mem_slice(pre, args.a1, args.a2 as Nat).is_some()
}

/// Postcondition of `sys_read` at the `SyscallArgs` boundary.
pub open(pub) ghost fn sys_read_ens(
    args: SyscallArgs,
    pre: MemView,
    ret: u64,
    post: MemView,
    _live: Seq<MemRange>,
    _img: Seq<MemRange>,
    _stk: MemRange,
) -> Prop {
    slice_buf_ens(pre, post, ret, args.a1, args.a2)
}

/// Precondition of `sys_close` at the `SyscallArgs` boundary.
pub open(pub) ghost fn sys_close_req(_args: SyscallArgs, _pre: MemView) -> Prop {
    true
}

/// Postcondition of `sys_close` at the `SyscallArgs` boundary.
pub open(pub) ghost fn sys_close_ens(
    _args: SyscallArgs,
    pre: MemView,
    ret: u64,
    post: MemView,
    _live: Seq<MemRange>,
    _img: Seq<MemRange>,
    _stk: MemRange,
) -> Prop {
    (ret == 0u64 || is_syscall_err(ret)) && mem_unchanged_outside(pre, post, 0u64, 0)
}

/// Precondition of `sys_getrandom` at the `SyscallArgs` boundary.
pub open(pub) ghost fn sys_getrandom_req(args: SyscallArgs, pre: MemView) -> Prop {
    (args.a1 as Int) <= (i64::MAX as Int) && read_mem_slice(pre, args.a0, args.a1 as Nat).is_some()
}

/// Postcondition of `sys_getrandom` at the `SyscallArgs` boundary.
pub open(pub) ghost fn sys_getrandom_ens(
    args: SyscallArgs,
    pre: MemView,
    ret: u64,
    post: MemView,
    _live: Seq<MemRange>,
    _img: Seq<MemRange>,
    _stk: MemRange,
) -> Prop {
    slice_buf_ens(pre, post, ret, args.a0, args.a1)
}

/// `sys_write` refines `tcb::spec::abi::syscall::pinned_syscall(SyscallKey::Write)`.
pub law sys_write_weakens_pinned()
    ensures weakens_syscall(SyscallKey::Write, sys_write_req, sys_write_ens)
    by crush([weakens_syscall, pinned_syscall, sys_write_req, sys_write_ens]);

/// `sys_read` refines `tcb::spec::abi::syscall::pinned_syscall(SyscallKey::Read)`.
pub law sys_read_weakens_pinned()
    ensures weakens_syscall(SyscallKey::Read, sys_read_req, sys_read_ens)
    by crush([weakens_syscall, pinned_syscall, sys_read_req, sys_read_ens]);

/// `sys_close` refines `tcb::spec::abi::syscall::pinned_syscall(SyscallKey::Close)`.
pub law sys_close_weakens_pinned()
    ensures weakens_syscall(SyscallKey::Close, sys_close_req, sys_close_ens)
    by crush([weakens_syscall, pinned_syscall, sys_close_req, sys_close_ens]);

/// `sys_getrandom` refines `tcb::spec::abi::syscall::pinned_syscall(SyscallKey::Getrandom)`.
pub law sys_getrandom_weakens_pinned()
    ensures weakens_syscall(SyscallKey::Getrandom, sys_getrandom_req, sys_getrandom_ens)
    by crush([weakens_syscall, pinned_syscall, sys_getrandom_req, sys_getrandom_ens]);

/// `OsError::from_syscall_ret` yields an error code in `1..=4095` for every Linux `-errno` word.
#[simp]
pub law os_error_from_syscall_ret_bounds(ret: u64)
    requires ret >= LINUX_ERRNO_MIN_U64
    ensures 1i32 <= OsError::from_syscall_ret(ret).raw_errno()
        && OsError::from_syscall_ret(ret).raw_errno() <= 4095i32
    by bv([OsError::from_syscall_ret, is_syscall_err, LINUX_ERRNO_MIN_U64]);
