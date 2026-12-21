//! Process resource limits (`getrlimit`), child process spawning, pipe capture, and POSIX
//! `waitpid` status decoding (`std/os/process.tl`).
//!
//! Binds `tcb/spec/abi/syscall`'s pinned `"getrlimit"` contract (`SyscallKey::Getrlimit`) by
//! refinement (`weakens_syscall`) and implements
//! `WIFEXITED`-first wait-status decoding so signal deaths such as `SIGABRT` (`0x0006` / `0x0086`,
//! whose exit byte is `0`) are never misclassified as clean exit `0`.
//! All trait impls are written by hand without `#[derive]`.

use crate::alloc::alloc::Alloc;
use crate::alloc::string::String;
use crate::alloc::vec::Vec;
use crate::clone::Clone;
use crate::cmp::View;
use crate::default::Default;
use crate::fmt::{Debug, Display, FmtError, Write};
use crate::mem::{Drop, align_of, size_of};
use crate::os::io::{
    EIO, EINTR, EINVAL, ENOMEM, Fd, OsError, close as io_close, read as io_read,
};
use crate::os::time::{NANOS_PER_MILLI, monotonic_ns};
use lang::array::splat;
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::ghost_num::Prop;
use lang::int::{i32, isize, u8, u32, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use lang::world::World;
use tactics_api::attrs::simp;
use tcb::spec::abi::import::MemRange;
use tcb::spec::abi::repr::{MemView, read_mem_slice};
use tcb::spec::abi::syscall::{
    SyscallArgs, SyscallKey, fixed_buf_ens, pinned_syscall, weakens_syscall,
};

// ---- Linux/POSIX resource limit and signal constants ------------------------------------------------

/// POSIX/Linux `RLIMIT_STACK` resource identifier (`3`, checked by `std::os::rt::_start`).
pub const RLIMIT_STACK: u32 = 3u32;

/// POSIX/Linux `RLIMIT_AS` address-space resource identifier (`9`).
pub const RLIMIT_AS: u32 = 9u32;

/// Sentinel unlimited `rlim_cur` / `rlim_max` value (`RLIM_INFINITY`).
pub const RLIM_INFINITY: u64 = 0xffff_ffff_ffff_ffffu64;

/// POSIX `SIGABRT` signal number (`6`).
pub const SIG_ABRT: u8 = 6u8;
/// POSIX `SIGKILL` signal number (`9`).
pub const SIG_KILL: u8 = 9u8;
/// POSIX `SIGSEGV` signal number (`11`).
pub const SIG_SEGV: u8 = 11u8;
/// POSIX `SIGTERM` signal number (`15`).
pub const SIG_TERM: u8 = 15u8;

// ---- C-ABI `RLimit`, `Pid`, `ExitStatus`, `Stdio`, `Command`, `Child`, `Output` ---------------------

/// POSIX `struct rlimit` (16 bytes, 8-byte aligned), matching `SyscallKey::Getrlimit` in
/// `tcb/spec/abi/syscall.tl`.
#[repr(C)]
pub struct RLimit {
    /// Current soft limit in bytes.
    pub rlim_cur: u64,
    /// Hard ceiling in bytes.
    pub rlim_max: u64,
}

impl Copy for RLimit {
    open(pub) fn copy(&self) -> (r: RLimit)
        ensures r == *self
    {
        RLimit { rlim_cur: self.rlim_cur, rlim_max: self.rlim_max }
    }
}

impl Clone for RLimit {
    open(pub) fn clone(&self) -> (c: RLimit)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for RLimit {
    open(pub) fn eq(&self, other: &RLimit) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.rlim_cur == other.rlim_cur && self.rlim_max == other.rlim_max
    }
    law eq_spec(a, b) by crush([RLimit::eq]);
}

impl Default for RLimit {
    open(pub) fn default() -> (r: RLimit)
        ensures r.rlim_cur == 0u64 && r.rlim_max == 0u64
    {
        RLimit { rlim_cur: 0u64, rlim_max: 0u64 }
    }
}

/// Strictly positive OS process identifier (`pid > 0`).
pub struct Pid {
    raw: i32,
} invariant {
    self.raw > 0i32
}

impl Copy for Pid {
    open fn copy(&self) -> (r: Pid)
        ensures r == *self
    {
        Pid { raw: self.raw }
    }
}

impl Clone for Pid {
    open fn clone(&self) -> (c: Pid)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for Pid {
    open fn eq(&self, other: &Pid) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.raw == other.raw
    }
    law eq_spec(a, b) by crush([Pid::eq]);
}

impl Ord for Pid {
    open fn cmp(&self, other: &Pid) -> (ord: Ordering)
        ensures ord == self.as_raw().cmp(&other.as_raw())
    {
        self.raw.cmp(&other.raw)
    }
    law cmp_eq(a, b) by crush([Pid::cmp]);
    law cmp_antisym(a, b) by crush([Pid::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([Pid::cmp]);
}

impl Pid {
    /// Wraps a strictly positive raw process identifier.
    pub open fn from_raw(raw: i32) -> (p: Pid)
        requires raw > 0i32
        ensures p.as_raw() == raw
    {
        Pid { raw }
    }

    /// Returns the underlying strictly positive integer PID.
    pub open fn as_raw(&self) -> (raw: i32)
        ensures raw > 0i32
    {
        self.raw
    }
}

/// Decoded POSIX `waitpid` termination status (Darwin and Linux ABI-identical).
pub enum ExitStatus {
    /// Process exited normally (`WIFEXITED(raw)`) with 8-bit status `code`.
    Exited(u8),
    /// Process terminated due to uncaught signal `sig` (`WIFSIGNALED(raw)`).
    Signaled {
        /// Low 7-bit signal number (`1..=126`).
        sig: u8,
        /// Whether a core dump was generated (`(raw & 0x80) != 0`).
        core_dumped: bool,
    },
    /// Process stopped by job-control or ptrace signal (`WIFSTOPPED(raw)`).
    Stopped(u8),
}

impl Copy for ExitStatus {
    open(pub) fn copy(&self) -> (r: ExitStatus)
        ensures r == *self
    {
        match self {
            ExitStatus::Exited(c) => ExitStatus::Exited(*c),
            ExitStatus::Signaled { sig, core_dumped } => ExitStatus::Signaled {
                sig: *sig,
                core_dumped: *core_dumped,
            },
            ExitStatus::Stopped(s) => ExitStatus::Stopped(*s),
        }
    }
}

impl Clone for ExitStatus {
    open(pub) fn clone(&self) -> (c: ExitStatus)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for ExitStatus {
    open(pub) fn eq(&self, other: &ExitStatus) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (ExitStatus::Exited(a), ExitStatus::Exited(b)) => *a == *b,
            (
                ExitStatus::Signaled { sig: sa, core_dumped: ca },
                ExitStatus::Signaled { sig: sb, core_dumped: cb },
            ) => *sa == *sb && *ca == *cb,
            (ExitStatus::Stopped(a), ExitStatus::Stopped(b)) => *a == *b,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([ExitStatus::eq]);
}

impl Display for ExitStatus {
    open(pub) ghost fn display_text(&self) -> Seq<u8> {
        match self {
            ExitStatus::Exited(c) => "exit status ".view() ++ c.display_text(),
            ExitStatus::Signaled { sig, .. } => "signal ".view() ++ sig.display_text(),
            ExitStatus::Stopped(s) => "stopped ".view() ++ s.display_text(),
        }
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        match self {
            ExitStatus::Exited(c) => {
                f.write_str("exit status ")?;
                Display::fmt(c, f)
            }
            ExitStatus::Signaled { sig, .. } => {
                f.write_str("signal ")?;
                Display::fmt(sig, f)
            }
            ExitStatus::Stopped(s) => {
                f.write_str("stopped ")?;
                Display::fmt(s, f)
            }
        }
    }
}

impl Debug for ExitStatus {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> {
        "ExitStatus(".view() ++ self.display_text() ++ ")".view()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str("ExitStatus(")?;
        Display::fmt(self, f)?;
        f.write_char(')')
    }
}

impl ExitStatus {
    /// True strictly when the process exited normally with status code `0`.
    pub open(pub) fn success(&self) -> (ok: bool)
        ensures ok <==> (*self == ExitStatus::Exited(0u8))
    {
        match self {
            ExitStatus::Exited(0u8) => true,
            _ => false,
        }
    }

    /// Returns `Option::Some(code)` on normal exit, or `Option::None` if signaled or stopped.
    pub open(pub) fn code(&self) -> (r: Option<u8>)
        ensures match self {
            ExitStatus::Exited(c) => r == Option::Some(*c),
            _ => r == Option::None,
        }
    {
        match self {
            ExitStatus::Exited(c) => Option::Some(*c),
            _ => Option::None,
        }
    }

    /// Returns `Option::Some(sig)` if killed by a signal, or `Option::None` otherwise.
    pub open(pub) fn signal(&self) -> (r: Option<u8>)
        ensures match self {
            ExitStatus::Signaled { sig, .. } => r == Option::Some(*sig),
            _ => r == Option::None,
        }
    {
        match self {
            ExitStatus::Signaled { sig, .. } => Option::Some(*sig),
            _ => Option::None,
        }
    }
}

/// Decodes raw POSIX `waitpid` status word, testing `WIFEXITED` (`(raw & 0x7f) == 0`) BEFORE
/// extracting `WEXITSTATUS` (`(raw >> 8) & 0xff`).
///
/// Prevents `SIGABRT` (`0x0006` or `0x0086`, whose exit byte is `0`) from ever decoding as
/// `ExitStatus::Exited(0)` (`tcb/checker/supervisor.tl`).
pub open(pub) fn decode_wait_status(raw: u32) -> (st: ExitStatus)
    ensures (match st { ExitStatus::Exited(_) => true, _ => false }) <==> ((raw & 0x7fu32) == 0u32)
    ensures st.success() <==> (((raw & 0x7fu32) == 0u32) && (((raw >> 8u32) & 0xffu32) == 0u32))
{
    let low7: u32 = raw & 0x7fu32;
    if low7 == 0u32 {
        ExitStatus::Exited(u8::truncate((raw >> 8u32) & 0xffu32))
    } else if (raw & 0xffu32) == 0x7fu32 {
        ExitStatus::Stopped(u8::truncate((raw >> 8u32) & 0xffu32))
    } else {
        ExitStatus::Signaled {
            sig: u8::truncate(low7),
            core_dumped: (raw & 0x80u32) != 0u32,
        }
    }
}

/// Standard-stream redirection policy for a spawned child process.
pub enum Stdio {
    /// Inherit the parent's descriptor.
    Inherit,
    /// Connect a fresh OS pipe between parent and child.
    Piped,
    /// Redirect to `/dev/null`.
    Null,
}

impl Copy for Stdio {
    open(pub) fn copy(&self) -> (r: Stdio)
        ensures r == *self
    {
        match self {
            Stdio::Inherit => Stdio::Inherit,
            Stdio::Piped => Stdio::Piped,
            Stdio::Null => Stdio::Null,
        }
    }
}

impl Clone for Stdio {
    open(pub) fn clone(&self) -> (c: Stdio)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for Stdio {
    open(pub) fn eq(&self, other: &Stdio) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (Stdio::Inherit, Stdio::Inherit)
            | (Stdio::Piped, Stdio::Piped)
            | (Stdio::Null, Stdio::Null) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([Stdio::eq]);
}

/// Optional OS resource bounds applied to a spawned child before `exec`.
pub struct ProcLimits {
    /// Optional `RLIMIT_AS` address-space cap in bytes.
    pub rlimit_as_bytes: Option<u64>,
    /// Optional `RLIMIT_STACK` stack cap in bytes.
    pub rlimit_stack_bytes: Option<u64>,
    /// Optional hard wall-clock timeout in milliseconds enforced by the parent waiter.
    pub wall_timeout_ms: Option<u64>,
}

impl Copy for ProcLimits {
    open(pub) fn copy(&self) -> (r: ProcLimits)
        ensures r == *self
    {
        ProcLimits {
            rlimit_as_bytes: self.rlimit_as_bytes.copy(),
            rlimit_stack_bytes: self.rlimit_stack_bytes.copy(),
            wall_timeout_ms: self.wall_timeout_ms.copy(),
        }
    }
}

impl Clone for ProcLimits {
    open(pub) fn clone(&self) -> (c: ProcLimits)
        ensures c == *self
    {
        self.copy()
    }
}

impl Default for ProcLimits {
    open(pub) fn default() -> (lim: ProcLimits)
        ensures lim.rlimit_as_bytes == Option::None
            && lim.rlimit_stack_bytes == Option::None
            && lim.wall_timeout_ms == Option::None
    {
        ProcLimits {
            rlimit_as_bytes: Option::None,
            rlimit_stack_bytes: Option::None,
            wall_timeout_ms: Option::None,
        }
    }
}

/// Builder describing a child process invocation (`program`, `args`, environment, stdio, and limits).
pub struct Command {
    program: String,
    args: Vec<String>,
    env_clear: bool,
    envs: Vec<(String, String)>,
    cwd: Option<String>,
    stdin: Stdio,
    stdout: Stdio,
    stderr: Stdio,
    limits: ProcLimits,
}

impl Drop for Command {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let Command { program, args, env_clear: _, envs, cwd, stdin: _, stdout: _, stderr: _, limits: _ } = self;
        let _ = (program, args, envs, cwd);
    }
}

impl Command {
    /// Creates a new `Command` targeting executable path `program`.
    pub fn new(program: &str) -> (cmd: Command) with Alloc
        ensures cmd.program_str().view() == program.view() && cmd.arg_count() == 0usize && cmd.env_count() == 0usize
    {
        Command {
            program: String::from_str(program),
            args: Vec::<String>::new(),
            env_clear: false,
            envs: Vec::<(String, String)>::new(),
            cwd: Option::None,
            stdin: Stdio::Inherit,
            stdout: Stdio::Inherit,
            stderr: Stdio::Inherit,
            limits: ProcLimits::default(),
        }
    }

    /// Borrows the executable path configured for `self`.
    pub open fn program_str(&self) -> (s: &str) {
        self.program.as_str()
    }

    /// Number of arguments added after `argv[0]`.
    pub open fn arg_count(&self) -> (n: usize) {
        self.args.len()
    }

    /// Number of explicit environment variable bindings added to `self`.
    pub open fn env_count(&self) -> (n: usize) {
        self.envs.len()
    }

    /// Whether the inherited environment will be cleared before launching the child.
    pub open fn is_env_cleared(&self) -> (cleared: bool) {
        self.env_clear
    }

    /// Whether an explicit working directory has been configured for the child.
    pub open fn has_cwd(&self) -> (set: bool) {
        self.cwd.is_some()
    }

    /// Configured standard input redirection for the child.
    pub open fn stdin_cfg(&self) -> (cfg: Stdio) {
        self.stdin.copy()
    }

    /// Configured standard output redirection for the child.
    pub open fn stdout_cfg(&self) -> (cfg: Stdio) {
        self.stdout.copy()
    }

    /// Configured standard error redirection for the child.
    pub open fn stderr_cfg(&self) -> (cfg: Stdio) {
        self.stderr.copy()
    }

    /// Configured resource limits and wall-clock timeout for the child.
    pub open fn proc_limits(&self) -> (lim: ProcLimits) {
        self.limits.copy()
    }

    /// Appends one command-line argument to `self`.
    pub fn arg(&mut self, a: &str) with Alloc
        ensures self.program_str().view() == old(self).program_str().view()
        ensures self.arg_count() == old(self).arg_count() + 1usize
    {
        self.args.push(String::from_str(a));
    }

    /// Sets or overrides environment variable `(key, val)` for the child process.
    pub fn env(&mut self, key: &str, val: &str) with Alloc
        ensures self.program_str().view() == old(self).program_str().view()
        ensures self.env_count() == old(self).env_count() + 1usize
    {
        self.envs.push((String::from_str(key), String::from_str(val)));
    }

    /// Clears the inherited environment before applying explicit `env` entries.
    pub fn env_clear(&mut self)
        ensures self.is_env_cleared()
    {
        self.env_clear = true;
    }

    /// Configures the child's working directory.
    pub fn current_dir(&mut self, dir: &str) with Alloc
        ensures self.has_cwd()
    {
        self.cwd = Option::Some(String::from_str(dir));
    }

    /// Configures child standard input redirection.
    pub fn stdin(&mut self, cfg: Stdio)
        ensures self.stdin_cfg() == cfg
    {
        self.stdin = cfg;
    }

    /// Configures child standard output redirection.
    pub fn stdout(&mut self, cfg: Stdio)
        ensures self.stdout_cfg() == cfg
    {
        self.stdout = cfg;
    }

    /// Configures child standard error redirection.
    pub fn stderr(&mut self, cfg: Stdio)
        ensures self.stderr_cfg() == cfg
    {
        self.stderr = cfg;
    }

    /// Sets resource limits and wall-clock timeout for the child.
    pub fn limits(&mut self, lim: ProcLimits)
        ensures self.proc_limits().wall_timeout_ms == lim.wall_timeout_ms
    {
        self.limits = lim;
    }
}

/// Handle to a running child process and its optional parent-side pipe descriptors.
pub struct Child {
    pid: Pid,
    stdin_fd: Option<Fd>,
    stdout_fd: Option<Fd>,
    stderr_fd: Option<Fd>,
}

impl Drop for Child {
    effect E = World;

    fn drop(self) with World {
        if let Option::Some(fd) = self.stdin_fd {
            let _ = io_close(fd);
        }
        if let Option::Some(fd) = self.stdout_fd {
            let _ = io_close(fd);
        }
        if let Option::Some(fd) = self.stderr_fd {
            let _ = io_close(fd);
        }
    }
}

impl Child {
    /// Returns the OS process identifier of the child.
    pub open fn pid(&self) -> (p: Pid) {
        self.pid
    }

    /// Blocks until the child terminates and returns `(raw_wait_status, decode_wait_status(raw))`.
    pub fn wait(&mut self) -> (r: Result<(u32, ExitStatus), OsError>) with World + div
        ensures match r {
            Result::Ok((raw, st)) => st == decode_wait_status(raw),
            Result::Err(e) => e.raw_errno() > 0i32,
        }
    {
        let mut raw_status: u32 = 0u32;
        loop {
            let rc = ffi_rt_waitpid(self.pid.as_raw(), &mut raw_status, 0u32);
            if rc > 0i32 {
                return Result::Ok((raw_status, decode_wait_status(raw_status)));
            }
            if rc == -EINTR {
                continue;
            }
            if rc < 0i32 {
                return Result::Err(decode_neg_i32_err(rc));
            }
        }
    }

    /// Sends signal `sig` (for example `SIG_KILL` or `SIG_TERM`) to the child process.
    pub fn send_signal(&mut self, sig: u8) -> (r: Result<(), OsError>) with World
        requires sig > 0u8
        ensures match r {
            Result::Ok(()) => true,
            Result::Err(e) => e.raw_errno() > 0i32,
        }
    {
        let rc = ffi_rt_kill(self.pid.as_raw(), sig as i32);
        if rc == 0i32 {
            Result::Ok(())
        } else {
            Result::Err(decode_neg_i32_err(rc))
        }
    }

    /// Waits for the child to exit while draining its piped `stdout` and `stderr` buffers.
    pub fn wait_with_output(self) -> (r: Result<Output, OsError>) with World + Alloc + div
        ensures match r {
            Result::Ok(out) => out.status == decode_wait_status(out.raw_wait_status),
            Result::Err(e) => e.raw_errno() > 0i32,
        }
    {
        wait_with_output_limits(self, Option::None)
    }
}

/// Captured completion record of a finished child process.
pub struct Output {
    /// Raw 32-bit POSIX `waitpid` status word.
    pub raw_wait_status: u32,
    /// Decoded `ExitStatus` equal to `decode_wait_status(self.raw_wait_status)`.
    pub status: ExitStatus,
    /// Whether the child was terminated due to exceeding `ProcLimits.wall_timeout_ms`.
    pub timed_out: bool,
    /// Observed wall-clock duration in milliseconds.
    pub wall_elapsed_ms: u64,
    /// Captured standard output bytes.
    pub stdout: Vec<u8>,
    /// Captured standard error bytes.
    pub stderr: Vec<u8>,
}

impl Drop for Output {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let Output { raw_wait_status: _, status: _, timed_out: _, wall_elapsed_ms: _, stdout, stderr } = self;
        let _ = (stdout, stderr);
    }
}

// ---- Pinned `#[syscall("getrlimit")]` binding (`tcb/spec/abi/syscall.tl`) ---------------------------

/// Queries OS resource limit `resource` into 16-byte 8-byte-aligned `rlim` (`SyscallKey::Getrlimit`).
///
/// Refines `tcb/spec/abi/syscall::pinned_syscall(SyscallKey::Getrlimit)`.
#[syscall("getrlimit")]
pub fn sys_getrlimit(resource: u32, rlim: &mut RLimit) -> (rc: i32) with World
    ensures rc == 0i32 || rc < 0i32;

// ---- Runtime child-process FFI bindings (`__tl_rt_*`) -----------------------------------------------

/// Non-blocking `waitpid` flag (`WNOHANG = 1`).
const WNOHANG_FLAG: u32 = 1u32;

/// C-ABI descriptor of a spawn request passed to `__tl_rt_spawn`.
#[repr(C)]
struct RawSpawnSpec {
    program_z: *const u8,
    argv_nul: *const u8,
    argv_len: usize,
    argc: usize,
    env_clear: u32,
    envp_nul: *const u8,
    envp_len: usize,
    envc: usize,
    cwd_z: *const u8,
    has_cwd: u32,
    stdin_mode: u32,
    stdout_mode: u32,
    stderr_mode: u32,
    has_rlimit_as: u32,
    rlimit_as: u64,
    has_rlimit_stack: u32,
    rlimit_stack: u64,
}

/// C-ABI result returned by `__tl_rt_spawn`.
#[repr(C)]
struct RawSpawnOut {
    pid: i32,
    stdin_fd: i32,
    stdout_fd: i32,
    stderr_fd: i32,
}

/// Ghost answer witness for `ffi_rt_spawn`.
ghost fn ffi_rt_spawn_answer(_spec: &RawSpawnSpec, _out: &mut RawSpawnOut) -> (rc: i32)
    ensures rc == 0i32 || rc < 0i32
{
    0i32
}

/// Spawns a child process from `spec`, populating `out` (`0` on success, `-errno` on failure).
#[ffi("__tl_rt_spawn", satisfied_by = ffi_rt_spawn_answer)]
fn ffi_rt_spawn(spec: &RawSpawnSpec, out: &mut RawSpawnOut) -> (rc: i32) with World
    ensures rc == 0i32 || rc < 0i32;

/// Ghost answer witness for `ffi_rt_waitpid`.
ghost fn ffi_rt_waitpid_answer(pid: i32, _raw_status: &mut u32, _flags: u32) -> (rc: i32)
    requires pid > 0i32
    ensures rc == pid || rc == 0i32 || rc < 0i32
{
    0i32
}

/// Waits on child `pid`, writing POSIX wait status into `raw_status` (`> 0` reaped, `0` running, `-errno` error).
#[ffi("__tl_rt_waitpid", satisfied_by = ffi_rt_waitpid_answer)]
fn ffi_rt_waitpid(pid: i32, raw_status: &mut u32, flags: u32) -> (rc: i32) with World
    requires pid > 0i32
    ensures rc == pid || rc == 0i32 || rc < 0i32;

/// Ghost answer witness for `ffi_rt_kill`.
ghost fn ffi_rt_kill_answer(pid: i32, sig: i32) -> (rc: i32)
    requires pid > 0i32 && sig > 0i32
    ensures rc == 0i32 || rc < 0i32
{
    0i32
}

/// Delivers signal `sig` to process `pid` (`0` on success, `-errno` on failure).
#[ffi("__tl_rt_kill", satisfied_by = ffi_rt_kill_answer)]
fn ffi_rt_kill(pid: i32, sig: i32) -> (rc: i32) with World
    requires pid > 0i32 && sig > 0i32
    ensures rc == 0i32 || rc < 0i32;

/// Ghost answer witness for `ffi_rt_poll_two`.
ghost fn ffi_rt_poll_two_answer(_fd0: i32, _fd1: i32, _timeout_ms: u32) -> (rc: i32)
    ensures rc <= 3i32
{
    0i32
}

/// Polls up to two pipe descriptors (`-1` ignored) for up to `timeout_ms` milliseconds.
///
/// Returns bitmask (`bit 0`: `fd0` readable/EOF, `bit 1`: `fd1` readable/EOF), `0` on timeout,
/// or `-errno` on error.
#[ffi("__tl_rt_poll_two", satisfied_by = ffi_rt_poll_two_answer)]
fn ffi_rt_poll_two(fd0: i32, fd1: i32, timeout_ms: u32) -> (rc: i32) with World
    ensures rc <= 3i32;

/// Decodes a negative `i32` syscall/runtime return into an `OsError`.
fn decode_neg_i32_err(rc: i32) -> (e: OsError)
    requires rc < 0i32
    ensures e.raw_errno() > 0i32
{
    if rc >= -4095i32 {
        OsError::from_neg_i32(rc)
    } else {
        OsError::from_errno(EIO)
    }
}

/// Encodes `Stdio` into the numeric mode expected by `RawSpawnSpec`.
fn stdio_mode_code(cfg: Stdio) -> u32 {
    match cfg {
        Stdio::Inherit => 0u32,
        Stdio::Piped => 1u32,
        Stdio::Null => 2u32,
    }
}

/// Appends NUL-free bytes `s` followed by a trailing `0u8` into `buf`, rejecting embedded NUL bytes.
fn push_c_str(buf: &mut Vec<u8>, s: &[u8]) -> (r: Result<(), OsError>) with Alloc
    ensures match r {
        Result::Ok(()) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    let max_len: usize = isize::MAX.cast_unsigned();
    if s.len() >= (max_len - buf.len()) {
        return Result::Err(OsError::from_errno(EINVAL));
    }
    for i in 0usize..s.len()
        invariant forall j in 0usize..i { s[j] != 0u8 }
    {
        if s[i] == 0u8 {
            return Result::Err(OsError::from_errno(EINVAL));
        }
    }
    buf.extend_from_slice(s);
    buf.push(0u8);
    Result::Ok(())
}

/// Internal spawn helper allowing explicit stdio overrides (used by both `spawn` and `output`).
fn spawn_with_stdio(
    cmd: &Command,
    stdin_cfg: Stdio,
    stdout_cfg: Stdio,
    stderr_cfg: Stdio,
) -> (r: Result<Child, OsError>) with World + Alloc
    ensures match r {
        Result::Ok(_) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    let mut prog_z = Vec::<u8>::new();
    push_c_str(&mut prog_z, cmd.program.as_bytes())?;

    let mut argv_buf = Vec::<u8>::new();
    push_c_str(&mut argv_buf, cmd.program.as_bytes())?;
    for i in 0usize..cmd.args.len() {
        push_c_str(&mut argv_buf, cmd.args[i].as_bytes())?;
    }

    let mut envp_buf = Vec::<u8>::new();
    let max_len: usize = isize::MAX.cast_unsigned();
    for i in 0usize..cmd.envs.len() {
        let k = cmd.envs[i].0.as_bytes();
        let v = cmd.envs[i].1.as_bytes();
        for j in 0usize..k.len() {
            if k[j] == 0u8 || k[j] == b'=' {
                return Result::Err(OsError::from_errno(EINVAL));
            }
        }
        for j in 0usize..v.len() {
            if v[j] == 0u8 {
                return Result::Err(OsError::from_errno(EINVAL));
            }
        }
        if k.len() >= (max_len - envp_buf.len())
            || (v.len() + 2usize) > (max_len - (envp_buf.len() + k.len()))
        {
            return Result::Err(OsError::from_errno(EINVAL));
        }
        envp_buf.extend_from_slice(k);
        envp_buf.push(b'=');
        envp_buf.extend_from_slice(v);
        envp_buf.push(0u8);
    }

    let mut cwd_z = Vec::<u8>::new();
    let has_cwd: u32 = match &cmd.cwd {
        Option::Some(dir) => {
            push_c_str(&mut cwd_z, dir.as_bytes())?;
            1u32
        }
        Option::None => {
            cwd_z.push(0u8);
            0u32
        }
    };

    let (has_rlimit_as, rlimit_as): (u32, u64) = match cmd.limits.rlimit_as_bytes {
        Option::Some(v) => (1u32, v),
        Option::None => (0u32, 0u64),
    };
    let (has_rlimit_stack, rlimit_stack): (u32, u64) = match cmd.limits.rlimit_stack_bytes {
        Option::Some(v) => (1u32, v),
        Option::None => (0u32, 0u64),
    };

    let spec = RawSpawnSpec {
        program_z: prog_z.as_ptr(),
        argv_nul: argv_buf.as_ptr(),
        argv_len: argv_buf.len(),
        argc: cmd.args.len() + 1usize,
        env_clear: if cmd.env_clear { 1u32 } else { 0u32 },
        envp_nul: envp_buf.as_ptr(),
        envp_len: envp_buf.len(),
        envc: cmd.envs.len(),
        cwd_z: cwd_z.as_ptr(),
        has_cwd,
        stdin_mode: stdio_mode_code(stdin_cfg),
        stdout_mode: stdio_mode_code(stdout_cfg),
        stderr_mode: stdio_mode_code(stderr_cfg),
        has_rlimit_as,
        rlimit_as,
        has_rlimit_stack,
        rlimit_stack,
    };

    let mut out = RawSpawnOut {
        pid: 0i32,
        stdin_fd: -1i32,
        stdout_fd: -1i32,
        stderr_fd: -1i32,
    };
    let rc = ffi_rt_spawn(&spec, &mut out);
    if rc < 0i32 {
        return Result::Err(decode_neg_i32_err(rc));
    }
    if out.pid <= 0i32 {
        if out.stdin_fd >= 0i32 {
            let _ = io_close(Fd::from_raw(out.stdin_fd));
        }
        if out.stdout_fd >= 0i32 {
            let _ = io_close(Fd::from_raw(out.stdout_fd));
        }
        if out.stderr_fd >= 0i32 {
            let _ = io_close(Fd::from_raw(out.stderr_fd));
        }
        return Result::Err(OsError::from_errno(EIO));
    }
    Result::Ok(Child {
        pid: Pid::from_raw(out.pid),
        stdin_fd: if out.stdin_fd >= 0i32 { Option::Some(Fd::from_raw(out.stdin_fd)) } else { Option::None },
        stdout_fd: if out.stdout_fd >= 0i32 { Option::Some(Fd::from_raw(out.stdout_fd)) } else { Option::None },
        stderr_fd: if out.stderr_fd >= 0i32 { Option::Some(Fd::from_raw(out.stderr_fd)) } else { Option::None },
    })
}

/// Reads one chunk from `fd` into `dst`, returning `true` if EOF was reached.
fn read_pipe_chunk(fd: Fd, dst: &mut Vec<u8>) -> (r: Result<bool, OsError>) with World + Alloc
    ensures match r {
        Result::Ok(_) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    let max_len: usize = isize::MAX.cast_unsigned();
    let mut chunk: [u8; 4096] = splat::<u8, 4096>(0u8);
    let step: Result<usize, OsError> = chunk.update_slice(|buf| io_read(fd, buf));
    match step {
        Result::Ok(0usize) => Result::Ok(true),
        Result::Ok(n) => {
            if n > (max_len - dst.len()) {
                return Result::Err(OsError::from_errno(ENOMEM));
            }
            dst.extend_from_slice(chunk.as_slice().sub_slice(0usize, n));
            Result::Ok(false)
        }
        Result::Err(e) => {
            if e.is_interrupted() {
                Result::Ok(false)
            } else {
                Result::Err(e)
            }
        }
    }
}

/// Drains `child`'s piped `stdout`/`stderr` while enforcing optional `wall_timeout_ms`, reaping
/// the child process and decoding its wait status `WIFEXITED`-first.
fn wait_with_output_limits(
    mut child: Child,
    wall_timeout_ms: Option<u64>,
) -> (r: Result<Output, OsError>) with World + Alloc + div
    ensures match r {
        Result::Ok(out) => out.status == decode_wait_status(out.raw_wait_status),
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    let start_ns: u64 = match monotonic_ns() {
        Result::Ok(ns) => ns,
        Result::Err(_) => 0u64,
    };

    if let Option::Some(in_fd) = child.stdin_fd.take() {
        let _ = io_close(in_fd);
    }

    let mut out_fd = child.stdout_fd.take();
    let mut err_fd = child.stderr_fd.take();
    let mut stdout = Vec::<u8>::new();
    let mut stderr = Vec::<u8>::new();
    let mut exited = false;
    let mut timed_out = false;
    let mut raw_status: u32 = 0u32;

    loop {
        if let Option::Some(limit_ms) = wall_timeout_ms {
            let now_ns: u64 = match monotonic_ns() {
                Result::Ok(ns) => ns,
                Result::Err(_) => start_ns,
            };
            let elapsed_ms: u64 = now_ns.saturating_sub(start_ns) / NANOS_PER_MILLI;
            if elapsed_ms >= limit_ms {
                timed_out = true;
                if !exited {
                    let _ = child.send_signal(SIG_KILL);
                }
                break;
            }
        }

        if out_fd.is_none() && err_fd.is_none() && (exited || wall_timeout_ms.is_none()) {
            break;
        }

        let fd0: i32 = match out_fd {
            Option::Some(fd) => fd.as_raw(),
            Option::None => -1i32,
        };
        let fd1: i32 = match err_fd {
            Option::Some(fd) => fd.as_raw(),
            Option::None => -1i32,
        };
        let poll_ms: u32 = match wall_timeout_ms {
            Option::Some(limit_ms) => {
                let now_ns: u64 = match monotonic_ns() {
                    Result::Ok(ns) => ns,
                    Result::Err(_) => start_ns,
                };
                let elapsed_ms: u64 = now_ns.saturating_sub(start_ns) / NANOS_PER_MILLI;
                if elapsed_ms >= limit_ms {
                    0u32
                } else {
                    let rem = limit_ms - elapsed_ms;
                    if rem < 25u64 { u32::narrow(rem) } else { 25u32 }
                }
            }
            Option::None => 50u32,
        };

        let ready = ffi_rt_poll_two(fd0, fd1, poll_ms);
        if ready < 0i32 && ready != -EINTR {
            if let Option::Some(fd) = out_fd.take() {
                let _ = io_close(fd);
            }
            if let Option::Some(fd) = err_fd.take() {
                let _ = io_close(fd);
            }
            return Result::Err(decode_neg_i32_err(ready));
        }
        if ready > 0i32 {
            if ((ready & 1i32) != 0i32) && let Option::Some(fd) = out_fd {
                match read_pipe_chunk(fd, &mut stdout) {
                    Result::Ok(true) => {
                        let _ = io_close(fd);
                        out_fd = Option::None;
                    }
                    Result::Ok(false) => {}
                    Result::Err(e) => {
                        let _ = io_close(fd);
                        out_fd = Option::None;
                        if let Option::Some(efd) = err_fd.take() {
                            let _ = io_close(efd);
                        }
                        return Result::Err(e);
                    }
                }
            }
            if ((ready & 2i32) != 0i32) && let Option::Some(fd) = err_fd {
                match read_pipe_chunk(fd, &mut stderr) {
                    Result::Ok(true) => {
                        let _ = io_close(fd);
                        err_fd = Option::None;
                    }
                    Result::Ok(false) => {}
                    Result::Err(e) => {
                        let _ = io_close(fd);
                        err_fd = Option::None;
                        if let Option::Some(ofd) = out_fd.take() {
                            let _ = io_close(ofd);
                        }
                        return Result::Err(e);
                    }
                }
            }
        }

        if !exited {
            let wrc = ffi_rt_waitpid(child.pid.as_raw(), &mut raw_status, WNOHANG_FLAG);
            if wrc > 0i32 {
                exited = true;
            }
        }
    }

    if let Option::Some(fd) = out_fd.take() {
        let _ = io_close(fd);
    }
    if let Option::Some(fd) = err_fd.take() {
        let _ = io_close(fd);
    }

    let (final_raw, final_status) = if exited {
        (raw_status, decode_wait_status(raw_status))
    } else {
        child.wait()?
    };

    let end_ns: u64 = match monotonic_ns() {
        Result::Ok(ns) => ns,
        Result::Err(_) => start_ns,
    };
    let wall_elapsed_ms: u64 = end_ns.saturating_sub(start_ns) / NANOS_PER_MILLI;

    Result::Ok(Output {
        raw_wait_status: final_raw,
        status: final_status,
        timed_out,
        wall_elapsed_ms,
        stdout,
        stderr,
    })
}

// ---- High-level process API -------------------------------------------------------------------------

/// Queries the current soft and hard resource limits for `resource` via `sys_getrlimit`.
pub fn getrlimit(resource: u32) -> (r: Result<RLimit, OsError>) with World
    ensures match r {
        Result::Ok(_) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    let mut lim = RLimit::default();
    let rc = sys_getrlimit(resource, &mut lim);
    if rc == 0i32 {
        Result::Ok(lim)
    } else if rc >= -4095i32 {
        Result::Err(OsError::from_neg_i32(rc))
    } else {
        Result::Err(OsError::from_errno(EIO))
    }
}

/// Returns the current process's soft `RLIMIT_STACK` limit in bytes.
pub fn stack_rlimit_bytes() -> (r: Result<u64, OsError>) with World
    ensures match r {
        Result::Ok(_) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    let lim = getrlimit(RLIMIT_STACK)?;
    Result::Ok(lim.rlim_cur)
}

/// Spawns a child process configured by `cmd`.
pub fn spawn(cmd: &Command) -> (r: Result<Child, OsError>) with World + Alloc
    ensures match r {
        Result::Ok(_) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    spawn_with_stdio(cmd, cmd.stdin.copy(), cmd.stdout.copy(), cmd.stderr.copy())
}

/// Spawns `cmd` with piped `stdout`/`stderr`, enforces `cmd.limits`, and collects its `Output`.
pub fn output(cmd: &Command) -> (r: Result<Output, OsError>) with World + Alloc + div
    ensures match r {
        Result::Ok(out) => out.status == decode_wait_status(out.raw_wait_status),
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    let child = spawn_with_stdio(cmd, cmd.stdin.copy(), Stdio::Piped, Stdio::Piped)?;
    wait_with_output_limits(child, cmd.limits.wall_timeout_ms)
}

// ---- Ghost syscall refinement specifications & laws -------------------------------------------------

/// Precondition of `sys_getrlimit` at the `SyscallArgs` boundary.
pub open(pub) ghost fn sys_getrlimit_req(args: SyscallArgs, pre: MemView) -> Prop {
    ((args.a1 & 7u64) == 0u64) && read_mem_slice(pre, args.a1, 16).is_some()
}

/// Postcondition of `sys_getrlimit` at the `SyscallArgs` boundary.
pub open(pub) ghost fn sys_getrlimit_ens(
    args: SyscallArgs,
    pre: MemView,
    ret: u64,
    post: MemView,
    _live: Seq<MemRange>,
    _img: Seq<MemRange>,
    _stk: MemRange,
) -> Prop {
    fixed_buf_ens(pre, post, ret, args.a1, 16)
}

/// `sys_getrlimit` refines `tcb::spec::abi::syscall::pinned_syscall(SyscallKey::Getrlimit)`.
pub law sys_getrlimit_weakens_pinned()
    ensures weakens_syscall(SyscallKey::Getrlimit, sys_getrlimit_req, sys_getrlimit_ens)
    by crush([weakens_syscall, pinned_syscall, sys_getrlimit_req, sys_getrlimit_ens]);

/// `RLimit` is 16 bytes with 8-byte alignment, matching `tcb/spec/abi/syscall.tl`.
pub law rlimit_layout_matches_tcb()
    ensures size_of::<RLimit>() == 16usize
    ensures align_of::<RLimit>() == 8usize
{
    by crush([size_of::ensures, align_of::ensures])
}

/// `SIGABRT` wait statuses (`0x0006` without core dump and `0x0086` with core dump) never decode as
/// `ExitStatus::Exited(0)` even though their high exit byte is `0`.
pub law sigabrt_never_success()
    ensures !decode_wait_status(0x0006u32).success()
    ensures !decode_wait_status(0x0086u32).success()
{
    by bv([decode_wait_status, ExitStatus::success])
}

/// Any raw wait status with non-zero low-7-bit signal bits never decodes as a normal `Exited`.
#[simp]
pub law signaled_raw_never_exited(raw: u32)
    requires (raw & 0x7fu32) != 0u32
    ensures match decode_wait_status(raw) {
        ExitStatus::Exited(_) => false,
        _ => true,
    }
    by bv([decode_wait_status]);
