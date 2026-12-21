//! Out-of-process kernel checker supervisor (`tcb/checker/supervisor.tl`).
//! Verifies the pinned checker binary's SHA-256 at its Nix store path before execution,
//! enforces address-space (`RLIMIT_AS`), stack (`RLIMIT_STACK` >= 64 MiB budget), and hard wall
//! timeouts, inspects raw `waitpid` signal bits (`WIFEXITED`) BEFORE `WEXITSTATUS` (blocking
//! `SIGABRT` `0x0006` whose exit byte is `0`), verifies the full expected declaration count
//! against truncated NDJSON streams, and classifies per-checker exit codes.

use crate::spec::prims::{Digest256, bytes_eq, digest256_eq, digest256_is_nonzero};

/// Required recursion stack floor enforced by `lean-gen` and `tl-replay` (64 MiB).
pub const REQUIRED_STACK_BUDGET_BYTES: u64 = 67_108_864;
/// Dedicated worker thread stack size configured for `lean-gen` (128 MiB).
pub const WORKER_STACK_FLOOR_BYTES: u64 = 134_217_728;
/// POSIX `SIGABRT` signal number (`raw waitpid` `0x0006`, or `0x0086` with core dump).
pub const SIG_ABRT: u8 = 6;
/// POSIX `SIGKILL` signal number (`raw waitpid` `0x0009`).
pub const SIG_KILL: u8 = 9;
/// POSIX `SIGSEGV` signal number (`raw waitpid` `0x000b`).
pub const SIG_SEGV: u8 = 11;

/// Which pinned external checker binary is being supervised.
#[derive(Copy)]
pub enum CheckerKind { LeanGen, LeanGenRef, TlReplay, Nanoda }
/// Target host platform for selecting the pinned Nix binary digest (`identity.toml`).
pub enum HostPlatform { Aarch64Macos, X86_64Linux }

/// Pinned binary identity read from `tcb/checker/identity.toml`.
pub struct CheckerPin {
    pub kind: CheckerKind,
    pub platform: HostPlatform,
    pub nix_store_path: &'static [u8],
    pub expected_sha256: Digest256,
    pub stack_budget_bytes: u64,
    pub counts_for_gates: bool,
}

/// Hard per-process resource bounds enforced by the OS launcher.
pub struct ResourceLimits {
    pub wall_timeout_ms: u64,
    pub rlimit_as_bytes: u64,
    pub rlimit_stack_bytes: u64,
    pub stack_budget_bytes: u64,
}

/// Maximum stdout/stderr byte capture size per supervised checker invocation (L0 fixed buffer, zero `std::alloc`).
pub const MAX_CHECKER_OUTPUT_BYTES: usize = 4096;

/// Raw outcome of one OS child execution before TCB verdict classification (fixed L0 buffers, zero `Vec`/`Alloc`).
pub struct RawProcOutput {
    pub raw_wait_status: u32,
    pub timed_out: bool,
    pub wall_elapsed_ms: u64,
    pub stdout_buf: [u8; 4096],
    pub stdout_len: usize,
    pub stderr_buf: [u8; 4096],
    pub stderr_len: usize,
}

/// Low-level OS failure before a child `waitpid` status exists.
pub enum OsLaunchErr { BinaryNotFound, PermissionDenied, RlimitRejected, SpawnFailed, IoFailed }

/// Decoded POSIX `waitpid` termination state (`Darwin` and `Linux` ABI-identical).
/// Low 7 bits hold `termsig` (`0` iff normal `_exit`/`exit`, `0x7f` iff stopped).
pub enum WaitStatus {
    /// Normal process exit (`WIFEXITED(raw)`): `(raw & 0x7f) == 0`, exit code `(raw >> 8) & 0xff`.
    Exited(u8),
    /// Killed by uncaught signal (`WIFSIGNALED(raw)`): `sig` in `1..=126`, `core_dumped = (raw & 0x80) != 0`.
    Signaled { sig: u8, core_dumped: bool },
    /// Stopped by job-control/ptrace signal (`WIFSTOPPED(raw)`): `(raw & 0xff) == 0x7f`.
    Stopped(u8),
}

/// Normalized checker exit classification across `lean-gen`, `tl-replay`, and `nanoda_bin`.
pub enum ExitClass { CleanZero, KernelRefused, BadInput, ResourceLimit, InternalError }

/// Why `supervise_checker` refused to issue an admission receipt.
pub enum SuperviseReject {
    InvalidNixStorePath,
    ZeroExpectedDeclarations,
    InvalidResourceLimits,
    GateDisallowedForPin,
    BinaryHashFailed(OsLaunchErr),
    BinaryHashMismatch { actual: Digest256 },
    LaunchFailed(OsLaunchErr),
    WallTimeout { elapsed_ms: u64, limit_ms: u64 },
    KilledBySignal { sig: u8, core_dumped: bool, raw_status: u32 },
    UnexpectedStop { stop_sig: u8, raw_status: u32 },
    MissingDeclarationStats,
    UnsafeOrPartialObserved { count: u64 },
    TruncatedDeclarationCount { expected: u64, verified: u64 },
    CheckerFailed { exit_code: u8, class: ExitClass },
}

/// Supervised admission receipt summary emitted only on a verified clean acceptance.
pub struct SupervisedAccept {
    pub binary_sha256: Digest256,
    pub verified_declarations: u64,
    pub wall_elapsed_ms: u64,
}

/// Host capability isolating raw filesystem hashing and `RLIMIT`-bounded process execution.
pub effect SupervisorOs {
    fn sha256_file(path: &[u8]) -> Result<Digest256, OsLaunchErr>;
    fn spawn_and_wait(
        path: &[u8],
        args: &[&[u8]],
        limits: &ResourceLimits,
    ) -> Result<RawProcOutput, OsLaunchErr>;
}

/// Checks that `path` resides under `/nix/store/` with a non-empty store derivation suffix.
pub open(pub) fn has_nix_store_prefix(path: &[u8]) -> (ok: bool)
    ensures ok ==> path.len() > 11
{
    let prefix: &[u8] = b"/nix/store/";
    path.len() > prefix.len() && bytes_eq(&path[..prefix.len()], prefix)
}

/// Validates that resource bounds are finite, non-zero, and honor the 64 MiB stack floor.
pub open(pub) fn limits_valid(pin: &CheckerPin, lim: &ResourceLimits) -> (ok: bool)
    ensures ok <==> (
        lim.wall_timeout_ms > 0u64
        && lim.rlimit_as_bytes > 0u64
        && lim.stack_budget_bytes >= REQUIRED_STACK_BUDGET_BYTES
        && lim.stack_budget_bytes == pin.stack_budget_bytes
        && lim.rlimit_stack_bytes >= lim.stack_budget_bytes
    )
{
    lim.wall_timeout_ms > 0u64
        && lim.rlimit_as_bytes > 0u64
        && lim.stack_budget_bytes >= REQUIRED_STACK_BUDGET_BYTES
        && lim.stack_budget_bytes == pin.stack_budget_bytes
        && lim.rlimit_stack_bytes >= lim.stack_budget_bytes
}

/// Decodes raw POSIX `waitpid` status, testing signal termination bits BEFORE `WEXITSTATUS`.
/// Prevents `SIGABRT` (`raw == 0x0006` or `0x0086`, where `(raw >> 8) & 0xff == 0`) from ever
/// being misread as `Exited(0)`.
pub open(pub) fn decode_wait_status(raw: u32) -> (st: WaitStatus)
    ensures (match st { WaitStatus::Exited(_) => true, _ => false }) <==> ((raw & 0x7fu32) == 0u32)
    ensures (match st { WaitStatus::Exited(0u8) => true, _ => false })
        <==> (((raw & 0x7fu32) == 0u32) && (((raw >> 8) & 0xffu32) == 0u32))
{
    let low7: u32 = raw & 0x7fu32;
    if low7 == 0u32 {
        WaitStatus::Exited(u8::truncate((raw >> 8) & 0xffu32))
    } else if (raw & 0xffu32) == 0x7fu32 {
        WaitStatus::Stopped(u8::truncate((raw >> 8) & 0xffu32))
    } else {
        WaitStatus::Signaled { sig: u8::truncate(low7), core_dumped: (raw & 0x80u32) != 0u32 }
    }
}

/// `SIGABRT` without core dump (`0x0006`) has exit byte `0` but decodes strictly to `Signaled`.
pub law sigabrt_raw_0x0006_never_exited_zero()
    ensures decode_wait_status(0x0006u32) == (WaitStatus::Signaled { sig: SIG_ABRT, core_dumped: false })
    by crush([decode_wait_status]);

/// `SIGABRT` with core dump (`0x0086`) has exit byte `0` but decodes strictly to `Signaled`.
pub law sigabrt_core_0x0086_never_exited_zero()
    ensures decode_wait_status(0x0086u32) == (WaitStatus::Signaled { sig: SIG_ABRT, core_dumped: true })
    by crush([decode_wait_status]);

/// Any non-zero low-7-bit signal status is excluded from `WaitStatus::Exited`.
pub law nonzero_termsig_never_exits(raw: u32)
    requires (raw & 0x7fu32) != 0u32
    ensures match decode_wait_status(raw) { WaitStatus::Exited(_) => false, _ => true }
    by crush([decode_wait_status]);

/// Tests whether `haystack` contains `needle` as a contiguous byte slice.
pub open(pub) fn contains_subslice(haystack: &[u8], needle: &[u8]) -> (found: bool)
    ensures found ==> needle.len() <= haystack.len()
{
    if needle.len() == 0usize { return true; }
    if haystack.len() < needle.len() { return false; }
    let limit: usize = haystack.len() - needle.len();
    let mut i: usize = 0usize;
    while i <= limit invariant i <= limit + 1 decreases (limit + 1usize) - i {
        if bytes_eq(&haystack[i..i + needle.len()], needle) { return true; }
        i += 1usize;
    }
    false
}

fn parse_u64_at(buf: &[u8], start: usize) -> Option<(u64, usize)> requires start <= buf.len() {
    let (mut pos, mut acc, mut digits) = (start, 0u64, 0usize);
    while pos < buf.len() && (b'0' <= buf[pos] && buf[pos] <= b'9')
        invariant start <= pos && pos <= buf.len()
        decreases buf.len() - pos
    {
        let d: u64 = (buf[pos] - b'0') as u64;
        if acc > (0xffff_ffff_ffff_ffffu64 - d) / 10u64 { return None; }
        acc = (acc * 10u64) + d;
        pos += 1usize;
        digits += 1usize;
    }
    if digits == 0usize { None } else { Some((acc, pos)) }
}

fn parse_framed_count(stdout: &[u8], pre: &[u8], suf: &[u8]) -> Option<u64> {
    if stdout.len() < pre.len() { return None; }
    let limit: usize = stdout.len() - pre.len();
    let mut i: usize = 0usize;
    while i <= limit invariant i <= limit + 1usize decreases (limit + 1usize) - i {
        if bytes_eq(&stdout[i..i + pre.len()], pre) {
            if let Some((decls, p1)) = parse_u64_at(stdout, i + pre.len()) {
                if p1 <= stdout.len() && stdout.len() - p1 >= suf.len() && bytes_eq(&stdout[p1..p1 + suf.len()], suf) {
                    return Some(decls);
                }
            }
        }
        i += 1usize;
    }
    None
}

/// Extracts `(verified_declarations, unsafe_or_partial_count)` from checker `--stats` / stdout:
/// `lean-gen` (`"<path>: <N> decls, <M> unsafe/partial"`), `tl-replay` (`"tcb-replay: accepted <N> declaration records"`),
/// and `nanoda_bin` (`"Checked <N> declarations with no errors"`).
pub fn parse_verified_counts(kind: &CheckerKind, stdout: &[u8]) -> (res: Option<(u64, u64)>)
    ensures stdout.len() == 0 ==> res == None
{
    if stdout.len() == 0usize { return None; }
    match kind {
        CheckerKind::LeanGen | CheckerKind::LeanGenRef => {
            if stdout.len() < 2usize { return None; }
            let (tag_d, tag_u): (&[u8], &[u8]) = (b" decls, ", b" unsafe/partial");
            let limit: usize = stdout.len() - 2usize;
            let mut i: usize = 0usize;
            while i <= limit invariant i <= limit + 1usize decreases (limit + 1usize) - i {
                if stdout[i] == b':' && stdout[i + 1usize] == b' ' {
                    if let Some((decls, p1)) = parse_u64_at(stdout, i + 2usize) {
                        if p1 <= stdout.len() && stdout.len() - p1 >= tag_d.len() && bytes_eq(&stdout[p1..p1 + tag_d.len()], tag_d) {
                            if let Some((unsf, p2)) = parse_u64_at(stdout, p1 + tag_d.len()) {
                                if p2 <= stdout.len() && stdout.len() - p2 >= tag_u.len() && bytes_eq(&stdout[p2..p2 + tag_u.len()], tag_u) {
                                    return Some((decls, unsf));
                                }
                            }
                        }
                    }
                }
                i += 1usize;
            }
            None
        }
        CheckerKind::TlReplay => {
            match parse_framed_count(stdout, b"tcb-replay: accepted ", b" declaration records") {
                Some(n) => Some((n, 0u64)),
                None => match parse_framed_count(stdout, b"VERIFIED ", b" declarations") {
                    Some(n) => Some((n, 0u64)),
                    None => None,
                }
            }
        }
        CheckerKind::Nanoda => match parse_framed_count(stdout, b"Checked ", b" declarations with no errors") {
            Some(n) => Some((n, 0u64)),
            None => None,
        }
    }
}

/// Classifies per-checker process exit codes (messages and split codes).
pub open(pub) fn classify_exit_code(kind: &CheckerKind, code: u8, stderr: &[u8]) -> (cls: ExitClass)
    ensures (code == 0u8) <==> (match cls { ExitClass::CleanZero => true, _ => false })
{
    if code == 0u8 { return ExitClass::CleanZero; }
    match kind {
        CheckerKind::LeanGen | CheckerKind::LeanGenRef => match code {
            1u8 => {
                if contains_subslice(stderr, b"too deep: the check was stopped") {
                    ExitClass::ResourceLimit
                } else if contains_subslice(stderr, b"format version") || contains_subslice(stderr, b"meta")
                    || contains_subslice(stderr, b"mdata is not supported")
                    || contains_subslice(stderr, b"is defined twice") || contains_subslice(stderr, b"is not defined yet")
                {
                    ExitClass::BadInput
                } else if contains_subslice(stderr, b"the extracted checks reject")
                    || contains_subslice(stderr, b"is not an allowed axiom")
                    || contains_subslice(stderr, b"rejects unsafe declarations")
                    || contains_subslice(stderr, b"never declares")
                {
                    ExitClass::KernelRefused
                } else {
                    ExitClass::InternalError
                }
            }
            2u8 => ExitClass::BadInput,
            3u8 => ExitClass::ResourceLimit,
            _ => ExitClass::InternalError,
        }
        CheckerKind::TlReplay => match code {
            1u8 => ExitClass::KernelRefused,
            2u8 => ExitClass::BadInput,
            3u8 => ExitClass::ResourceLimit,
            _ => ExitClass::InternalError,
        }
        CheckerKind::Nanoda => match code {
            1u8 | 101u8 => ExitClass::KernelRefused,
            2u8 => ExitClass::BadInput,
            _ => ExitClass::InternalError,
        }
    }
}

/// Whether a refusal may be cached (`kc`: signals, timeouts, and truncations are never cached).
pub open(pub) fn failure_is_cacheable(err: &SuperviseReject) -> (ok: bool)
    ensures ok <==> (match err { SuperviseReject::CheckerFailed { class: ExitClass::KernelRefused, .. } => true, _ => false })
{
    match err {
        SuperviseReject::CheckerFailed { class: ExitClass::KernelRefused, .. } => true,
        _ => false,
    }
}

/// Launches `pin` under `limits` after verifying its SHA-256 on disk, decodes raw `waitpid`
/// status (`WIFEXITED` first), and requires `verified_declarations == expected_declarations`.
pub fn supervise_checker(
    pin: &CheckerPin,
    args: &[&[u8]],
    limits: &ResourceLimits,
    expected_declarations: u64,
    for_counted_gate: bool,
) -> (res: Result<SupervisedAccept, SuperviseReject>) with SupervisorOs
    ensures match res {
        Ok(acc) => expected_declarations > 0u64
            && acc.verified_declarations == expected_declarations
            && digest256_eq(&acc.binary_sha256, &pin.expected_sha256),
        Err(_) => true,
    }
{
    if expected_declarations == 0u64 { return Err(SuperviseReject::ZeroExpectedDeclarations); }
    if for_counted_gate && !pin.counts_for_gates { return Err(SuperviseReject::GateDisallowedForPin); }
    if !has_nix_store_prefix(pin.nix_store_path) || !digest256_is_nonzero(&pin.expected_sha256) {
        return Err(SuperviseReject::InvalidNixStorePath);
    }
    if !limits_valid(pin, limits) { return Err(SuperviseReject::InvalidResourceLimits); }

    let disk_hash: Digest256 = match SupervisorOs::sha256_file(pin.nix_store_path) {
        Ok(h) => h,
        Err(e) => return Err(SuperviseReject::BinaryHashFailed(e)),
    };
    if !digest256_eq(&disk_hash, &pin.expected_sha256) {
        return Err(SuperviseReject::BinaryHashMismatch { actual: disk_hash });
    }
    let raw_out: RawProcOutput = match SupervisorOs::spawn_and_wait(pin.nix_store_path, args, limits) {
        Ok(o) => o,
        Err(e) => return Err(SuperviseReject::LaunchFailed(e)),
    };
    if raw_out.timed_out {
        return Err(SuperviseReject::WallTimeout { elapsed_ms: raw_out.wall_elapsed_ms, limit_ms: limits.wall_timeout_ms });
    }
    let exit_code: u8 = match decode_wait_status(raw_out.raw_wait_status) {
        WaitStatus::Signaled { sig, core_dumped } => {
            return Err(SuperviseReject::KilledBySignal { sig, core_dumped, raw_status: raw_out.raw_wait_status });
        }
        WaitStatus::Stopped(stop_sig) => {
            return Err(SuperviseReject::UnexpectedStop { stop_sig, raw_status: raw_out.raw_wait_status });
        }
        WaitStatus::Exited(code) => code,
    };
    let stderr_n: usize = if raw_out.stderr_len <= MAX_CHECKER_OUTPUT_BYTES { raw_out.stderr_len } else { MAX_CHECKER_OUTPUT_BYTES };
    let stdout_n: usize = if raw_out.stdout_len <= MAX_CHECKER_OUTPUT_BYTES { raw_out.stdout_len } else { MAX_CHECKER_OUTPUT_BYTES };
    if exit_code != 0u8 {
        return Err(SuperviseReject::CheckerFailed { exit_code, class: classify_exit_code(&pin.kind, exit_code, &raw_out.stderr_buf[..stderr_n]) });
    }
    let (verified_decls, unsafe_count) = match parse_verified_counts(&pin.kind, &raw_out.stdout_buf[..stdout_n]) {
        Some(pair) => pair,
        None => return Err(SuperviseReject::MissingDeclarationStats),
    };
    if unsafe_count != 0u64 { return Err(SuperviseReject::UnsafeOrPartialObserved { count: unsafe_count }); }
    if verified_decls != expected_declarations {
        return Err(SuperviseReject::TruncatedDeclarationCount { expected: expected_declarations, verified: verified_decls });
    }
    Ok(SupervisedAccept { binary_sha256: disk_hash, verified_declarations: verified_decls, wall_elapsed_ms: raw_out.wall_elapsed_ms })
}
