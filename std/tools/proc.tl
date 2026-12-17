//! Supervised child-process execution helper (`std/tools/proc.tl`).
//!
//! Pure userland Tactile supervisor layer over `std::os::process`,
//! `std::os::time`, `std::os::fs`, and `std::tools::blake3` (zero `#[ffi]` or `#[syscall]`
//! declarations). Verifies optional expected binary BLAKE3 identity before launch, applies
//! `RLIMIT_AS` / `RLIMIT_STACK` / wall-clock timeout bounds, enforces output size caps, and
//! classifies exit status strictly `WIFEXITED`-first so signal terminations (`SIGABRT` `0x0006` /
//! `0x0086`) never masquerade as `ProcVerdict::ExitedZero`. All trait impls are written by hand.

use crate::alloc::alloc::Alloc;
use crate::alloc::string::String;
use crate::alloc::vec::Vec;
use crate::clone::Clone;
use crate::default::Default;
use crate::fmt::{Debug, Display, FmtError, Write};
use crate::mem::Drop;
use crate::os::fs;
use crate::os::io::OsError;
use crate::os::process::{
    Command, ExitStatus, ProcLimits, SIG_ABRT, Stdio, decode_wait_status, output,
};
use crate::os::time::Duration;
use crate::tools::blake3::{Digest, hash as blake3_hash};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use lang::world::World;
use tactics_api::attrs::simp;

// ---- Defaults & policy types ------------------------------------------------------------------------

/// Default maximum captured bytes per output stream (`16 MiB`).
pub const DEFAULT_MAX_OUTPUT_BYTES: usize = 16_777_216usize;

/// Resource, identity, and timeout policy enforced on a supervised child execution.
pub struct ExecPolicy {
    /// Hard wall-clock timeout (`wall_timeout > Duration::ZERO` for valid policies).
    pub wall_timeout: Duration,
    /// Optional `RLIMIT_AS` virtual address-space ceiling in bytes.
    pub rlimit_as_bytes: Option<u64>,
    /// Optional `RLIMIT_STACK` stack limit in bytes.
    pub rlimit_stack_bytes: Option<u64>,
    /// Optional expected BLAKE3 digest of the executable binary checked on disk before launch.
    pub expected_blake3: Option<Digest>,
    /// Maximum allowed byte length of captured `stdout` and `stderr` individually.
    pub max_output_bytes: usize,
}

impl Copy for ExecPolicy {
    fn copy(&self) -> (r: ExecPolicy)
        ensures r == *self
    {
        ExecPolicy {
            wall_timeout: self.wall_timeout.copy(),
            rlimit_as_bytes: self.rlimit_as_bytes.copy(),
            rlimit_stack_bytes: self.rlimit_stack_bytes.copy(),
            expected_blake3: self.expected_blake3.copy(),
            max_output_bytes: self.max_output_bytes,
        }
    }
}

impl Clone for ExecPolicy {
    fn clone(&self) -> (c: ExecPolicy)
        ensures c == *self
    {
        self.copy()
    }
}

impl Default for ExecPolicy {
    fn default() -> (p: ExecPolicy)
        ensures p.wall_timeout == Duration::from_secs(15u64)
            && p.max_output_bytes == DEFAULT_MAX_OUTPUT_BYTES
    {
        ExecPolicy {
            wall_timeout: Duration::from_secs(15u64),
            rlimit_as_bytes: Option::None,
            rlimit_stack_bytes: Option::None,
            expected_blake3: Option::None,
            max_output_bytes: DEFAULT_MAX_OUTPUT_BYTES,
        }
    }
}

/// Complete specification of a supervised child invocation.
pub struct ProcSpec {
    /// Executable path to verify (if pinned) and spawn.
    pub program: String,
    /// Ordered command-line arguments after `argv[0]`.
    pub args: Vec<String>,
    /// Whether to clear the inherited environment before adding `envs`.
    pub env_clear: bool,
    /// Explicit environment variable bindings passed to the child.
    pub envs: Vec<(String, String)>,
    /// Optional working directory for the child.
    pub cwd: Option<String>,
    /// Resource, identity, and timeout policy.
    pub policy: ExecPolicy,
}

impl Drop for ProcSpec {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ProcSpec { program, args, env_clear: _, envs, cwd, policy: _ } = self;
        let _ = (program, args, envs, cwd);
    }
}

impl ProcSpec {
    /// Creates a `ProcSpec` targeting `program` with `ExecPolicy::default()`.
    pub fn new(program: &str) -> (spec: ProcSpec) with Alloc
        ensures spec.program.view() == program.view()
    {
        ProcSpec {
            program: String::from_str(program),
            args: Vec::<String>::new(),
            env_clear: false,
            envs: Vec::<(String, String)>::new(),
            cwd: Option::None,
            policy: ExecPolicy::default(),
        }
    }

    /// Appends one command-line argument to `self`.
    pub fn push_arg(&mut self, a: &str) with Alloc
        ensures self.args.view().len() == old(self).args.view().len() + 1
    {
        self.args.push(String::from_str(a));
    }

    /// Sets an explicit environment variable `(key, val)` for the child.
    pub fn set_env(&mut self, key: &str, val: &str) with Alloc
        ensures self.envs.view().len() == old(self).envs.view().len() + 1
    {
        self.envs.push((String::from_str(key), String::from_str(val)));
    }
}

/// Normalized termination verdict produced by `classify_run` and `run_supervised`.
pub enum ProcVerdict {
    /// Process exited cleanly via `WIFEXITED` with status `0` within wall timeout.
    ExitedZero,
    /// Process exited normally via `WIFEXITED` with non-zero status code (`1..=255`).
    NonZeroExit(u8),
    /// Process was killed by an uncaught OS signal (`SIGABRT`, `SIGKILL`, `SIGSEGV`, ..).
    KilledBySignal {
        /// Signal number (`1..=126`).
        sig: u8,
        /// Whether the kernel produced a core dump.
        core_dumped: bool,
    },
    /// Process was stopped by a job-control or ptrace signal.
    Stopped(u8),
    /// Process exceeded its configured wall-clock timeout and was terminated.
    TimedOut,
}

impl Copy for ProcVerdict {
    open(pub) fn copy(&self) -> (r: ProcVerdict)
        ensures r == *self
    {
        match self {
            ProcVerdict::ExitedZero => ProcVerdict::ExitedZero,
            ProcVerdict::NonZeroExit(c) => ProcVerdict::NonZeroExit(*c),
            ProcVerdict::KilledBySignal { sig, core_dumped } => ProcVerdict::KilledBySignal {
                sig: *sig,
                core_dumped: *core_dumped,
            },
            ProcVerdict::Stopped(s) => ProcVerdict::Stopped(*s),
            ProcVerdict::TimedOut => ProcVerdict::TimedOut,
        }
    }
}

impl Clone for ProcVerdict {
    open(pub) fn clone(&self) -> (c: ProcVerdict)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for ProcVerdict {
    open(pub) fn eq(&self, other: &ProcVerdict) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (ProcVerdict::ExitedZero, ProcVerdict::ExitedZero)
            | (ProcVerdict::TimedOut, ProcVerdict::TimedOut) => true,
            (ProcVerdict::NonZeroExit(a), ProcVerdict::NonZeroExit(b)) => *a == *b,
            (
                ProcVerdict::KilledBySignal { sig: sa, core_dumped: ca },
                ProcVerdict::KilledBySignal { sig: sb, core_dumped: cb },
            ) => *sa == *sb && *ca == *cb,
            (ProcVerdict::Stopped(a), ProcVerdict::Stopped(b)) => *a == *b,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([ProcVerdict::eq]);
}

impl Display for ProcVerdict {
    open(pub) ghost fn display_text(&self) -> Seq<u8> {
        match self {
            ProcVerdict::ExitedZero => "exited(0)".view(),
            ProcVerdict::NonZeroExit(c) => "exited(".view() ++ c.display_text() ++ ")".view(),
            ProcVerdict::KilledBySignal { sig, .. } => "signal(".view() ++ sig.display_text() ++ ")".view(),
            ProcVerdict::Stopped(s) => "stopped(".view() ++ s.display_text() ++ ")".view(),
            ProcVerdict::TimedOut => "timed out".view(),
        }
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        match self {
            ProcVerdict::ExitedZero => f.write_str("exited(0)"),
            ProcVerdict::NonZeroExit(c) => {
                f.write_str("exited(")?;
                Display::fmt(c, f)?;
                f.write_char(')')
            }
            ProcVerdict::KilledBySignal { sig, .. } => {
                f.write_str("signal(")?;
                Display::fmt(sig, f)?;
                f.write_char(')')
            }
            ProcVerdict::Stopped(s) => {
                f.write_str("stopped(")?;
                Display::fmt(s, f)?;
                f.write_char(')')
            }
            ProcVerdict::TimedOut => f.write_str("timed out"),
        }
    }
}

impl Debug for ProcVerdict {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> {
        "ProcVerdict(".view() ++ self.display_text() ++ ")".view()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str("ProcVerdict(")?;
        Display::fmt(self, f)?;
        f.write_char(')')
    }
}

impl ProcVerdict {
    /// True strictly for `ProcVerdict::ExitedZero`.
    pub open(pub) fn is_clean_zero(&self) -> (ok: bool)
        ensures ok <==> (*self == ProcVerdict::ExitedZero)
    {
        match self {
            ProcVerdict::ExitedZero => true,
            _ => false,
        }
    }
}

/// Complete report returned by a supervised child execution.
pub struct ProcReport {
    /// Raw 32-bit POSIX `waitpid` status word.
    pub raw_wait_status: u32,
    /// Normalized verdict matching `classify_run(raw_wait_status, timed_out)`.
    pub verdict: ProcVerdict,
    /// Measured wall-clock execution duration.
    pub elapsed: Duration,
    /// Captured standard output bytes (bounded by `policy.max_output_bytes`).
    pub stdout: Vec<u8>,
    /// Captured standard error bytes (bounded by `policy.max_output_bytes`).
    pub stderr: Vec<u8>,
}

impl Drop for ProcReport {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ProcReport { raw_wait_status: _, verdict: _, elapsed: _, stdout, stderr } = self;
        let _ = (stdout, stderr);
    }
}

/// Error preventing or rejecting a supervised child execution.
pub enum ProcError {
    /// Underlying OS error while hashing, spawning, or waiting for the child.
    Os(OsError),
    /// Configured `ExecPolicy` was invalid (zero timeout or zero output cap).
    InvalidPolicy,
    /// On-disk binary BLAKE3 digest did not match `policy.expected_blake3`.
    BinaryDigestMismatch {
        /// Expected pinned BLAKE3 digest.
        expected: Digest,
        /// Actual BLAKE3 digest hashed from disk.
        actual: Digest,
    },
    /// Child `stdout` or `stderr` exceeded `policy.max_output_bytes`.
    OutputLimitExceeded {
        /// Configured byte ceiling that was exceeded.
        limit: usize,
    },
}

impl Copy for ProcError {
    fn copy(&self) -> (r: ProcError)
        ensures r == *self
    {
        match self {
            ProcError::Os(e) => ProcError::Os(e.copy()),
            ProcError::InvalidPolicy => ProcError::InvalidPolicy,
            ProcError::BinaryDigestMismatch { expected, actual } => ProcError::BinaryDigestMismatch {
                expected: expected.copy(),
                actual: actual.copy(),
            },
            ProcError::OutputLimitExceeded { limit } => ProcError::OutputLimitExceeded {
                limit: *limit,
            },
        }
    }
}

impl Clone for ProcError {
    fn clone(&self) -> (c: ProcError)
        ensures c == *self
    {
        self.copy()
    }
}

// ---- Policy validation, classification, binary verification, and supervised launch ------------------

/// Checks that `policy` specifies a non-zero finite timeout and non-zero output cap.
pub open(pub) fn policy_valid(policy: &ExecPolicy) -> (ok: bool)
    ensures ok <==> (!policy.wall_timeout.is_zero() && policy.max_output_bytes > 0usize)
{
    !policy.wall_timeout.is_zero() && policy.max_output_bytes > 0usize
}

/// Classifies `(raw_wait_status, timed_out)` into a normalized `ProcVerdict`.
///
/// Checks `timed_out` first, then delegates to `std::os::process::decode_wait_status` (`WIFEXITED`
/// before `WEXITSTATUS`) so timeouts and signal terminations such as `SIGABRT` (`0x0006`, `0x0086`)
/// can never produce `ProcVerdict::ExitedZero`.
pub open(pub) fn classify_run(raw_wait_status: u32, timed_out: bool) -> (v: ProcVerdict)
    ensures timed_out ==> (v == ProcVerdict::TimedOut)
    ensures v.is_clean_zero()
        <==> (!timed_out && ((raw_wait_status & 0x7fu32) == 0u32) && (((raw_wait_status >> 8u32) & 0xffu32) == 0u32))
{
    if timed_out {
        return ProcVerdict::TimedOut;
    }
    match decode_wait_status(raw_wait_status) {
        ExitStatus::Exited(0u8) => ProcVerdict::ExitedZero,
        ExitStatus::Exited(code) => ProcVerdict::NonZeroExit(code),
        ExitStatus::Signaled { sig, core_dumped } => ProcVerdict::KilledBySignal { sig, core_dumped },
        ExitStatus::Stopped(stop_sig) => ProcVerdict::Stopped(stop_sig),
    }
}

/// Reads the executable at `path` and verifies that its BLAKE3 digest equals `expected`.
pub fn verify_binary_digest(path: &str, expected: Digest) -> (r: Result<Digest, ProcError>) with World + Alloc + div
    ensures match r {
        Result::Ok(d) => d == expected,
        Result::Err(_) => true,
    }
{
    let bytes = match fs::read(path) {
        Result::Ok(bs) => bs,
        Result::Err(e) => return Result::Err(ProcError::Os(e)),
    };
    let actual = blake3_hash(bytes.as_slice());
    if actual != expected {
        return Result::Err(ProcError::BinaryDigestMismatch { expected, actual });
    }
    Result::Ok(actual)
}

/// Executes `spec` under `spec.policy` (verifying optional pinned BLAKE3 binary digest first,
/// enforcing `RLIMIT_AS`/`RLIMIT_STACK`/wall timeout, capturing stdout/stderr within bounds, and
/// decoding `waitpid` status strictly `WIFEXITED`-first).
pub fn run_supervised(spec: &ProcSpec) -> (r: Result<ProcReport, ProcError>) with World + Alloc + div
    ensures match r {
        Result::Ok(rep) => rep.stdout.len() <= spec.policy.max_output_bytes
            && rep.stderr.len() <= spec.policy.max_output_bytes,
        Result::Err(_) => true,
    }
{
    if !policy_valid(&spec.policy) {
        return Result::Err(ProcError::InvalidPolicy);
    }
    if let Option::Some(expected) = spec.policy.expected_blake3 {
        let _ = verify_binary_digest(spec.program.as_str(), expected)?;
    }
    let Option::Some(timeout_ms) = spec.policy.wall_timeout.as_millis_checked() else {
        return Result::Err(ProcError::InvalidPolicy);
    };
    let mut cmd = Command::new(spec.program.as_str());
    if spec.env_clear {
        cmd.env_clear();
    }
    for i in 0usize..spec.args.len()
        invariant cmd.arg_count() == i
    {
        cmd.arg(spec.args[i].as_str());
    }
    for i in 0usize..spec.envs.len()
        invariant cmd.env_count() == i
    {
        cmd.env(spec.envs[i].0.as_str(), spec.envs[i].1.as_str());
    }
    if let Option::Some(dir) = &spec.cwd {
        cmd.current_dir(dir.as_str());
    }
    cmd.stdin(Stdio::Null);
    cmd.stdout(Stdio::Piped);
    cmd.stderr(Stdio::Piped);
    cmd.limits(ProcLimits {
        rlimit_as_bytes: spec.policy.rlimit_as_bytes,
        rlimit_stack_bytes: spec.policy.rlimit_stack_bytes,
        wall_timeout_ms: Option::Some(timeout_ms),
    });
    let out = match output(&cmd) {
        Result::Ok(o) => o,
        Result::Err(e) => return Result::Err(ProcError::Os(e)),
    };
    if out.stdout.len() > spec.policy.max_output_bytes || out.stderr.len() > spec.policy.max_output_bytes {
        return Result::Err(ProcError::OutputLimitExceeded { limit: spec.policy.max_output_bytes });
    }
    let verdict = classify_run(out.raw_wait_status, out.timed_out);
    Result::Ok(ProcReport {
        raw_wait_status: out.raw_wait_status,
        verdict,
        elapsed: Duration::from_millis(out.wall_elapsed_ms),
        stdout: out.stdout,
        stderr: out.stderr,
    })
}

/// Convenience helper running `program` with `args` under a finite wall-clock `timeout`.
pub fn run_with_timeout(
    program: &str,
    args: &[&str],
    timeout: Duration,
) -> (r: Result<ProcReport, ProcError>) with World + Alloc + div
    requires !timeout.is_zero()
    ensures match r {
        Result::Ok(rep) => rep.stdout.len() <= DEFAULT_MAX_OUTPUT_BYTES
            && rep.stderr.len() <= DEFAULT_MAX_OUTPUT_BYTES,
        Result::Err(_) => true,
    }
{
    let mut spec = ProcSpec::new(program);
    spec.policy.wall_timeout = timeout;
    for i in 0usize..args.len()
        invariant spec.args.len() == i
    {
        spec.push_arg(args[i]);
    }
    run_supervised(&spec)
}

// ---- Laws -------------------------------------------------------------------------------------------

/// A timed-out execution always classifies as `ProcVerdict::TimedOut` and never `ExitedZero`.
#[simp]
pub law timed_out_never_exited_zero(raw: u32)
    ensures classify_run(raw, true) == ProcVerdict::TimedOut
    by simp([classify_run]);

/// `SIGABRT` (`0x0006` without core dump and `0x0086` with core dump) always classifies as
/// `KilledBySignal` with `sig == SIG_ABRT`, never `ExitedZero`.
pub law sigabrt_never_exited_zero()
    ensures classify_run(0x0006u32, false) == (ProcVerdict::KilledBySignal { sig: SIG_ABRT, core_dumped: false })
    ensures classify_run(0x0086u32, false) == (ProcVerdict::KilledBySignal { sig: SIG_ABRT, core_dumped: true })
{
    by bv([classify_run, decode_wait_status, SIG_ABRT])
}

/// `ProcVerdict::ExitedZero` holds if and only if the child did not time out, exited normally
/// (`(raw & 0x7f) == 0`), and had exit code `0` (`((raw >> 8) & 0xff) == 0`).
pub law exited_zero_iff_clean(raw: u32, timed_out: bool)
    ensures classify_run(raw, timed_out).is_clean_zero()
        <==> (!timed_out && ((raw & 0x7fu32) == 0u32) && (((raw >> 8u32) & 0xffu32) == 0u32))
    by bv([classify_run, ProcVerdict::is_clean_zero, decode_wait_status]);
