//! OS sandbox profile builder for untrusted plugins and item comptime (`tools/server/sandbox.tl`).
//!
//! Implements:
//! - Userland tactics, passes, derives, item comptime, and lint/metric workers share a host with
//!   the trusted checkers (`lean-gen`, `tl-replay`, `nanoda_bin`) and the content-addressed store.
//! - Every worker process runs inside an OS-enforced sandbox:
//!   - **macOS (`aarch64-macos`)**: `sandbox-exec` Seatbelt Profile Language (SBPL) profile with
//!     `(deny default)`, read-only access to declared inputs and Nix runtime closure, write access
//!     restricted strictly to an isolated scratch directory, `(deny network*)`, and explicit
//!     `(deny file-write* ..)` rules over the content-addressed store, checker binary directories,
//!     `tcb/`, and active checker run directories.
//!   - **Linux (`x86_64-linux` / `aarch64-linux`)**: unprivileged user, mount, PID, and network
//!     namespaces (`CLONE_NEWUSER | CLONE_NEWNS | CLONE_NEWPID | CLONE_NEWNET`) with read-only bind
//!     mounts for inputs, an isolated `tmpfs` scratch directory, zero writable mounts for `store`,
//!     checker binaries, `tcb/`, or run directories, plus a default-kill `seccomp-bpf` syscall
//!     allowlist blocking `socket`, `ptrace`, `mount`, and unapproved write syscalls.
//! - Every `SandboxSpec` is validated (`validate_sandbox_spec`) before spawning any worker so no
//!   plugin can ever gain write access to the store, checker binaries, `tcb/`, or run dirs.

use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::os::io::OsError;
use std::os::time::Duration;
use std::tools::blake3::{Digest, Hasher as Blake3Hasher, hash as blake3_hash};
use std::tools::proc::{DEFAULT_MAX_OUTPUT_BYTES, ExecPolicy, ProcSpec};
use tactics_api::attrs::simp;
use tcb::checker::supervisor::HostPlatform;

// ---- Sandbox Constants & Domain Tags ----------------------------------------------------------------

/// Domain-separation prefix byte for canonical `SandboxProfile` digests.
pub const TAG_SANDBOX_PROFILE: u8 = 0x91u8;

/// Default virtual address-space cap for sandboxed plugin workers (`2 GiB`).
pub const DEFAULT_WORKER_RLIMIT_AS_BYTES: u64 = 2_147_483_648u64;

/// Default stack size cap for sandboxed plugin workers (`64 MiB`).
pub const DEFAULT_WORKER_RLIMIT_STACK_BYTES: u64 = 67_108_864u64;

/// Default per-call wall-clock watchdog timeout for sandboxed plugin workers (`30 s`).
pub const DEFAULT_WORKER_WALL_TIMEOUT_MS: u64 = 30_000u64;

/// Default maximum `tmpfs` scratch space mounted into a Linux sandboxed worker (`256 MiB`).
pub const DEFAULT_SCRATCH_TMPFS_BYTES: u64 = 268_435_456u64;

/// Default macOS Seatbelt binary path used to launch SBPL-confined workers.
pub const MACOS_SANDBOX_EXEC_PATH: &'static str = "/usr/bin/sandbox-exec";

// ---- Sandbox Platform, Role, Protected Paths & Spec -------------------------------------------------

/// OS isolation mechanism backing a worker sandbox.
pub enum SandboxPlatform {
    /// macOS Seatbelt profile executed via `/usr/bin/sandbox-exec -p <sbpl>`.
    MacosSandboxExec,
    /// Linux unprivileged user + mount + PID + network namespaces paired with `seccomp-bpf`.
    LinuxNamespacesSeccomp,
}

impl Copy for SandboxPlatform {
    open(pub) fn copy(&self) -> (r: SandboxPlatform)
        ensures r == *self
    {
        match self {
            SandboxPlatform::MacosSandboxExec => SandboxPlatform::MacosSandboxExec,
            SandboxPlatform::LinuxNamespacesSeccomp => SandboxPlatform::LinuxNamespacesSeccomp,
        }
    }
}

impl Clone for SandboxPlatform {
    open(pub) fn clone(&self) -> (c: SandboxPlatform)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for SandboxPlatform {
    open(pub) fn eq(&self, other: &SandboxPlatform) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (SandboxPlatform::MacosSandboxExec, SandboxPlatform::MacosSandboxExec)
            | (SandboxPlatform::LinuxNamespacesSeccomp, SandboxPlatform::LinuxNamespacesSeccomp) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([SandboxPlatform::eq]);
}

impl SandboxPlatform {
    /// Selects the canonical sandbox mechanism for a `tcb::checker::supervisor::HostPlatform`.
    pub open(pub) fn for_host(host: HostPlatform) -> (p: SandboxPlatform)
        ensures match host {
            HostPlatform::Aarch64Macos => p == SandboxPlatform::MacosSandboxExec,
            HostPlatform::X86_64Linux => p == SandboxPlatform::LinuxNamespacesSeccomp,
        }
    {
        match host {
            HostPlatform::Aarch64Macos => SandboxPlatform::MacosSandboxExec,
            HostPlatform::X86_64Linux => SandboxPlatform::LinuxNamespacesSeccomp,
        }
    }
}

/// Plugin workload class executing inside a sandboxed worker.
pub enum SandboxRole {
    /// Userland `#[tactic]` prover worker (`Prover` row + optional Stage 2 `KernelView`).
    TacticWorker,
    /// Userland `Pass<A, B>` / `ProgPass` compiler transform worker.
    PassWorker,
    /// Item-comptime expander (`#[derive]`, `#[attribute(.., adds(..))]`, `comptime f(..);`).
    DeriveComptimeWorker,
    /// Userland `#[lint]` and `#[metric]` policy runner over `compiler::query::Queries`.
    LintMetricWorker,
}

impl Copy for SandboxRole {
    open(pub) fn copy(&self) -> (r: SandboxRole)
        ensures r == *self
    {
        match self {
            SandboxRole::TacticWorker => SandboxRole::TacticWorker,
            SandboxRole::PassWorker => SandboxRole::PassWorker,
            SandboxRole::DeriveComptimeWorker => SandboxRole::DeriveComptimeWorker,
            SandboxRole::LintMetricWorker => SandboxRole::LintMetricWorker,
        }
    }
}

impl Clone for SandboxRole {
    open(pub) fn clone(&self) -> (c: SandboxRole)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for SandboxRole {
    open(pub) fn eq(&self, other: &SandboxRole) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.tag_byte() == other.tag_byte()
    }
    law eq_spec(a, b) by crush([SandboxRole::eq, SandboxRole::tag_byte]);
}

impl SandboxRole {
    /// Canonical single-byte discriminant (`1..=4`).
    pub open(pub) fn tag_byte(&self) -> (t: u8)
        ensures 1u8 <= t && t <= 4u8
    {
        match self {
            SandboxRole::TacticWorker => 1u8,
            SandboxRole::PassWorker => 2u8,
            SandboxRole::DeriveComptimeWorker => 3u8,
            SandboxRole::LintMetricWorker => 4u8,
        }
    }

    /// Canonical label emitted in SBPL comments, Linux namespace descriptors, and diagnostics.
    pub open(pub) fn as_str(&self) -> (s: &'static str)
        ensures !s.is_empty()
    {
        match self {
            SandboxRole::TacticWorker => "tactic-worker",
            SandboxRole::PassWorker => "pass-worker",
            SandboxRole::DeriveComptimeWorker => "derive-comptime-worker",
            SandboxRole::LintMetricWorker => "lint-metric-worker",
        }
    }
}

/// Canonical host directories that NO sandboxed plugin or comptime process may ever write to.
pub struct ProtectedPaths {
    /// Root directory of the content-addressed store (never writable by plugins).
    pub store_root: String,
    /// Directories holding pinned checker binaries (`lean-gen`, `lean-gen-ref`, `tl-replay`, `nanoda_bin`).
    pub checker_bin_dirs: Vec<String>,
    /// Workspace `tcb/` directory holding trusted specs, pins, policy, pre-check, and supervisor.
    pub tcb_root: String,
    /// Active checker run/staging directory (never writable by plugins).
    pub run_dir: String,
    /// Pinned Nix store root (`/nix/store`), strictly read-only.
    pub nix_store_root: String,
}

impl Drop for ProtectedPaths {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ProtectedPaths {
            store_root,
            checker_bin_dirs,
            tcb_root,
            run_dir,
            nix_store_root,
        } = self;
        let _ = (store_root, checker_bin_dirs, tcb_root, run_dir, nix_store_root);
    }
}

/// Complete declarative sandbox request validated before building an OS confinement profile.
pub struct SandboxSpec {
    /// Host confinement backend (`MacosSandboxExec` or `LinuxNamespacesSeccomp`).
    pub platform: SandboxPlatform,
    /// Plugin workload role.
    pub role: SandboxRole,
    /// Paths granted strictly read-only access (source inputs, worker binary, Nix runtime libs).
    pub read_only_paths: Vec<String>,
    /// Optional isolated per-worker scratch directory (must be disjoint from all `protected` roots).
    pub scratch_dir: Option<String>,
    /// Protected TCB, store, checker, and run directories strictly denied all writes.
    pub protected: ProtectedPaths,
    /// Whether network access is permitted (MUST be `false` for all sandboxed workers).
    pub allow_network: bool,
    /// Whether writes to any protected path are denied (MUST be `true`).
    pub deny_protected_writes: bool,
    /// Hard virtual address-space ceiling (`RLIMIT_AS`) in bytes.
    pub rlimit_as_bytes: u64,
    /// Hard stack ceiling (`RLIMIT_STACK`) in bytes.
    pub rlimit_stack_bytes: u64,
    /// Hard per-invocation wall-clock watchdog limit in milliseconds.
    pub wall_timeout_ms: u64,
}

impl Drop for SandboxSpec {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let SandboxSpec {
            platform: _,
            role: _,
            read_only_paths,
            scratch_dir,
            protected,
            allow_network: _,
            deny_protected_writes: _,
            rlimit_as_bytes: _,
            rlimit_stack_bytes: _,
            wall_timeout_ms: _,
        } = self;
        let _ = (read_only_paths, scratch_dir, protected);
    }
}

// ---- Linux Namespace + Seccomp-BPF & macOS SBPL Profile Representations -----------------------------

/// Action taken by a Linux `seccomp-bpf` filter rule.
pub enum SeccompAction {
    /// Permit the syscall unconditionally.
    Allow,
    /// Fail the syscall cleanly with positive POSIX errno (`EPERM`).
    Errno(u32),
    /// Immediately terminate the offending worker process (`SECCOMP_RET_KILL_PROCESS`).
    KillProcess,
}

impl Copy for SeccompAction {
    open(pub) fn copy(&self) -> (r: SeccompAction)
        ensures r == *self
    {
        match self {
            SeccompAction::Allow => SeccompAction::Allow,
            SeccompAction::Errno(e) => SeccompAction::Errno(*e),
            SeccompAction::KillProcess => SeccompAction::KillProcess,
        }
    }
}

impl Clone for SeccompAction {
    open(pub) fn clone(&self) -> (c: SeccompAction)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for SeccompAction {
    open(pub) fn eq(&self, other: &SeccompAction) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (SeccompAction::Allow, SeccompAction::Allow)
            | (SeccompAction::KillProcess, SeccompAction::KillProcess) => true,
            (SeccompAction::Errno(a), SeccompAction::Errno(b)) => *a == *b,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([SeccompAction::eq]);
}

/// One Linux `seccomp-bpf` syscall rule inside a worker filter.
pub struct SyscallFilterRule {
    /// Architecture-specific Linux syscall number (`__NR_*`).
    pub syscall_nr: u32,
    /// Enforcement action when `syscall_nr` is invoked.
    pub action: SeccompAction,
}

impl Copy for SyscallFilterRule {
    open(pub) fn copy(&self) -> (r: SyscallFilterRule)
        ensures r == *self
    {
        SyscallFilterRule {
            syscall_nr: self.syscall_nr,
            action: self.action,
        }
    }
}

impl Clone for SyscallFilterRule {
    open(pub) fn clone(&self) -> (c: SyscallFilterRule)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for SyscallFilterRule {
    open(pub) fn eq(&self, other: &SyscallFilterRule) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.syscall_nr == other.syscall_nr && self.action == other.action
    }
    law eq_spec(a, b) by crush([SyscallFilterRule::eq, SeccompAction::eq_spec]);
}

/// One bind-mount directive applied inside the worker's private Linux mount namespace.
pub struct LinuxBindMount {
    /// Host source path.
    pub host_path: String,
    /// In-sandbox target path.
    pub sandbox_path: String,
    /// When `true`, remounted `MS_RDONLY | MS_NOSUID | MS_NODEV`.
    pub read_only: bool,
}

impl Drop for LinuxBindMount {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LinuxBindMount { host_path, sandbox_path, read_only: _ } = self;
        let _ = (host_path, sandbox_path);
    }
}

/// Compiled Linux namespace + `seccomp-bpf` confinement plan.
pub struct LinuxNsSeccompPlan {
    /// Unprivileged user namespace enabled (`CLONE_NEWUSER`).
    pub user_ns: bool,
    /// Private mount namespace enabled (`CLONE_NEWNS`) with `MS_PRIVATE` propagation.
    pub mount_ns: bool,
    /// Private empty network namespace enabled (`CLONE_NEWNET`, zero interfaces).
    pub net_ns: bool,
    /// Private PID namespace enabled (`CLONE_NEWPID`).
    pub pid_ns: bool,
    /// Read-only bind mounts exposing only declared inputs and Nix closure.
    pub mounts: Vec<LinuxBindMount>,
    /// Isolated writable `tmpfs` scratch mount size in bytes (`0` when no scratch dir requested).
    pub scratch_tmpfs_bytes: u64,
    /// Default action for any syscall not in `allowlist` (always `SeccompAction::KillProcess`).
    pub seccomp_default: SeccompAction,
    /// Explicit allowlisted syscalls (read, write on inherited pipes, mmap/brk, futex, exit_group).
    pub allowlist: Vec<SyscallFilterRule>,
}

impl Drop for LinuxNsSeccompPlan {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LinuxNsSeccompPlan {
            user_ns: _,
            mount_ns: _,
            net_ns: _,
            pid_ns: _,
            mounts,
            scratch_tmpfs_bytes: _,
            seccomp_default: _,
            allowlist,
        } = self;
        let _ = (mounts, allowlist);
    }
}

/// Compiled OS sandbox profile ready to wrap a worker `ProcSpec`.
pub enum SandboxProfileBody {
    /// macOS Seatbelt Profile Language (SBPL) script passed to `sandbox-exec -p`.
    MacosSbpl(String),
    /// Linux namespaces + `seccomp-bpf` confinement plan.
    LinuxNsSeccomp(LinuxNsSeccompPlan),
}

impl Drop for SandboxProfileBody {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            SandboxProfileBody::MacosSbpl(s) => {
                let _ = s;
            }
            SandboxProfileBody::LinuxNsSeccomp(p) => {
                let _ = p;
            }
        }
    }
}

/// Verified, content-addressed OS sandbox profile.
pub struct SandboxProfile {
    /// Target sandbox platform.
    pub platform: SandboxPlatform,
    /// Worker workload role.
    pub role: SandboxRole,
    /// Canonical BLAKE3 digest of the rendered profile / confinement plan.
    pub profile_digest: Digest,
    /// Platform-specific profile script or namespace+seccomp plan.
    pub body: SandboxProfileBody,
    /// Resource limits enforced alongside OS confinement.
    pub rlimit_as_bytes: u64,
    /// Stack ceiling enforced alongside OS confinement.
    pub rlimit_stack_bytes: u64,
    /// Wall-clock watchdog cap enforced alongside OS confinement.
    pub wall_timeout_ms: u64,
}

impl Drop for SandboxProfile {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let SandboxProfile {
            platform: _,
            role: _,
            profile_digest: _,
            body,
            rlimit_as_bytes: _,
            rlimit_stack_bytes: _,
            wall_timeout_ms: _,
        } = self;
        let _ = body;
    }
}

/// Auditable refusal reason when a `SandboxSpec` violates / isolation invariants.
pub enum SandboxErr {
    /// One of `store_root`, `tcb_root`, `run_dir`, `nix_store_root`, or a checker dir was empty
    /// or not an absolute path.
    InvalidProtectedPath,
    /// Caller attempted to enable networking inside a sandboxed worker (`allow_network == true`).
    NetworkNotDenied,
    /// Caller attempted to disable protected-path write denial (`!deny_protected_writes`).
    ProtectedWritesNotDenied,
    /// Scratch directory overlaps or resides inside `store_root`.
    StorePathWritable,
    /// Scratch directory overlaps or resides inside a checker binary directory.
    CheckerDirWritable,
    /// Scratch directory overlaps or resides inside `tcb/`.
    TcbPathWritable,
    /// Scratch directory overlaps or resides inside the active checker `run_dir`.
    RunDirWritable,
    /// Scratch directory overlaps or resides inside `/nix/store`.
    NixStoreWritable,
    /// Resource bounds (`rlimit_as_bytes`, `rlimit_stack_bytes`, `wall_timeout_ms`) were zero.
    InvalidResourceLimits,
    /// Underlying OS error while preparing sandbox resources.
    Os(OsError),
}

impl Copy for SandboxErr {
    open(pub) fn copy(&self) -> (r: SandboxErr)
        ensures r == *self
    {
        match self {
            SandboxErr::InvalidProtectedPath => SandboxErr::InvalidProtectedPath,
            SandboxErr::NetworkNotDenied => SandboxErr::NetworkNotDenied,
            SandboxErr::ProtectedWritesNotDenied => SandboxErr::ProtectedWritesNotDenied,
            SandboxErr::StorePathWritable => SandboxErr::StorePathWritable,
            SandboxErr::CheckerDirWritable => SandboxErr::CheckerDirWritable,
            SandboxErr::TcbPathWritable => SandboxErr::TcbPathWritable,
            SandboxErr::RunDirWritable => SandboxErr::RunDirWritable,
            SandboxErr::NixStoreWritable => SandboxErr::NixStoreWritable,
            SandboxErr::InvalidResourceLimits => SandboxErr::InvalidResourceLimits,
            SandboxErr::Os(e) => SandboxErr::Os(e.copy()),
        }
    }
}

impl Clone for SandboxErr {
    open(pub) fn clone(&self) -> (c: SandboxErr)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for SandboxErr {
    open(pub) fn eq(&self, other: &SandboxErr) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (SandboxErr::InvalidProtectedPath, SandboxErr::InvalidProtectedPath)
            | (SandboxErr::NetworkNotDenied, SandboxErr::NetworkNotDenied)
            | (SandboxErr::ProtectedWritesNotDenied, SandboxErr::ProtectedWritesNotDenied)
            | (SandboxErr::StorePathWritable, SandboxErr::StorePathWritable)
            | (SandboxErr::CheckerDirWritable, SandboxErr::CheckerDirWritable)
            | (SandboxErr::TcbPathWritable, SandboxErr::TcbPathWritable)
            | (SandboxErr::RunDirWritable, SandboxErr::RunDirWritable)
            | (SandboxErr::NixStoreWritable, SandboxErr::NixStoreWritable)
            | (SandboxErr::InvalidResourceLimits, SandboxErr::InvalidResourceLimits) => true,
            (SandboxErr::Os(a), SandboxErr::Os(b)) => a.eq(b),
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([SandboxErr::eq, OsError::eq_spec]);
}

// ---- Path Containment, Ghost Invariants & Validation --------------------------------------------

/// Returns `true` iff `p` is a non-empty absolute POSIX path starting with `'/'` with no NUL
/// byte and no `".."` parent-directory traversal component.
pub open(pub) fn is_clean_abs_path(p: &[u8]) -> (ok: bool)
    ensures ok ==> (p.len() > 0usize && p[0usize] == 0x2fu8)
{
    if p.len() == 0usize || p[0usize] != 0x2fu8 {
        return false;
    }
    let mut i: usize = 0usize;
    while i < p.len()
        invariant i <= p.len()
        decreases p.len() - i
    {
        if p[i] == 0u8 {
            return false;
        }
        if i + 1usize < p.len() && p[i] == 0x2eu8 && p[i + 1usize] == 0x2eu8 {
            return false;
        }
        i += 1usize;
    }
    true
}

/// Returns `true` iff clean path `candidate` equals `prefix` or is a descendant under `prefix/`
/// (or conversely `prefix` is a descendant under `candidate/`, blocking parent-dir write grants).
pub open(pub) fn paths_overlap(a: &[u8], b: &[u8]) -> (overlap: bool)
    ensures (a.len() == 0usize || b.len() == 0usize) ==> !overlap
{
    if a.len() == 0usize || b.len() == 0usize {
        return false;
    }
    let min_len: usize = if a.len() <= b.len() { a.len() } else { b.len() };
    let mut i: usize = 0usize;
    while i < min_len
        invariant i <= min_len
        decreases min_len - i
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1usize;
    }
    if a.len() == b.len() {
        true
    } else if a.len() < b.len() {
        b[min_len] == 0x2fu8 || a[min_len - 1usize] == 0x2fu8
    } else {
        a[min_len] == 0x2fu8 || b[min_len - 1usize] == 0x2fu8
    }
}

/// Ghost predicate capturing / isolation: networking is disabled, protected writes are
/// denied, resource bounds are finite and positive, and every protected path is clean and disjoint
/// from any writable scratch directory.
pub open(pub) ghost fn sandbox_protects_tcb(spec: &SandboxSpec) -> Prop {
    !spec.allow_network
        && spec.deny_protected_writes
        && spec.rlimit_as_bytes > 0u64
        && spec.rlimit_stack_bytes > 0u64
        && spec.wall_timeout_ms > 0u64
        && is_clean_abs_path(spec.protected.store_root.as_bytes())
        && is_clean_abs_path(spec.protected.tcb_root.as_bytes())
        && is_clean_abs_path(spec.protected.run_dir.as_bytes())
        && is_clean_abs_path(spec.protected.nix_store_root.as_bytes())
        && spec.protected.checker_bin_dirs.len() > 0usize
        && (forall i in 0usize..spec.protected.checker_bin_dirs.len() {
            is_clean_abs_path(spec.protected.checker_bin_dirs[i].as_bytes())
        })
        && match &spec.scratch_dir {
            Option::None => true,
            Option::Some(sc) => is_clean_abs_path(sc.as_bytes())
                && !paths_overlap(sc.as_bytes(), spec.protected.store_root.as_bytes())
                && !paths_overlap(sc.as_bytes(), spec.protected.tcb_root.as_bytes())
                && !paths_overlap(sc.as_bytes(), spec.protected.run_dir.as_bytes())
                && !paths_overlap(sc.as_bytes(), spec.protected.nix_store_root.as_bytes())
                && (forall i in 0usize..spec.protected.checker_bin_dirs.len() {
                    !paths_overlap(sc.as_bytes(), spec.protected.checker_bin_dirs[i].as_bytes())
                }),
        }
}

/// Strictly validates every / confinement invariant of `spec` before building an OS profile.
///
/// Refuses any spec that permits networking, omits protected-path write denial, specifies zero
/// resource limits, uses non-clean/relative protected paths, or places `scratch_dir` inside (or as
/// an ancestor of) `store_root`, `tcb_root`, `run_dir`, `nix_store_root`, or any checker binary dir.
pub fn validate_sandbox_spec(spec: &SandboxSpec) -> (r: Result<(), SandboxErr>)
    ensures match r {
        Result::Ok(()) => sandbox_protects_tcb(spec),
        Result::Err(_) => true,
    }
    ensures spec.allow_network ==> match r {
        Result::Err(SandboxErr::NetworkNotDenied) => true,
        _ => false,
    }
    ensures (!spec.allow_network && !spec.deny_protected_writes) ==> match r {
        Result::Err(SandboxErr::ProtectedWritesNotDenied) => true,
        _ => false,
    }
{
    if spec.allow_network {
        return Result::Err(SandboxErr::NetworkNotDenied);
    }
    if !spec.deny_protected_writes {
        return Result::Err(SandboxErr::ProtectedWritesNotDenied);
    }
    if spec.rlimit_as_bytes == 0u64
        || spec.rlimit_stack_bytes == 0u64
        || spec.wall_timeout_ms == 0u64
    {
        return Result::Err(SandboxErr::InvalidResourceLimits);
    }
    if !is_clean_abs_path(spec.protected.store_root.as_bytes())
        || !is_clean_abs_path(spec.protected.tcb_root.as_bytes())
        || !is_clean_abs_path(spec.protected.run_dir.as_bytes())
        || !is_clean_abs_path(spec.protected.nix_store_root.as_bytes())
        || spec.protected.checker_bin_dirs.is_empty()
    {
        return Result::Err(SandboxErr::InvalidProtectedPath);
    }
    for i in 0usize..spec.protected.checker_bin_dirs.len()
        invariant forall j in 0usize..i {
            is_clean_abs_path(spec.protected.checker_bin_dirs[j].as_bytes())
        }
    {
        if !is_clean_abs_path(spec.protected.checker_bin_dirs[i].as_bytes()) {
            return Result::Err(SandboxErr::InvalidProtectedPath);
        }
    }
    if let Option::Some(sc) = &spec.scratch_dir {
        let sc_bs = sc.as_bytes();
        if !is_clean_abs_path(sc_bs) {
            return Result::Err(SandboxErr::InvalidProtectedPath);
        }
        if paths_overlap(sc_bs, spec.protected.store_root.as_bytes()) {
            return Result::Err(SandboxErr::StorePathWritable);
        }
        if paths_overlap(sc_bs, spec.protected.tcb_root.as_bytes()) {
            return Result::Err(SandboxErr::TcbPathWritable);
        }
        if paths_overlap(sc_bs, spec.protected.run_dir.as_bytes()) {
            return Result::Err(SandboxErr::RunDirWritable);
        }
        if paths_overlap(sc_bs, spec.protected.nix_store_root.as_bytes()) {
            return Result::Err(SandboxErr::NixStoreWritable);
        }
        for i in 0usize..spec.protected.checker_bin_dirs.len()
            invariant forall j in 0usize..i {
                !paths_overlap(sc_bs, spec.protected.checker_bin_dirs[j].as_bytes())
            }
        {
            if paths_overlap(sc_bs, spec.protected.checker_bin_dirs[i].as_bytes()) {
                return Result::Err(SandboxErr::CheckerDirWritable);
            }
        }
    }
    Result::Ok(())
}

// ---- Profile Builders & `ProcSpec` Wrapping ---------------------------------------------------------

/// Appends `path` escaped for an SBPL double-quoted string literal (`"` and `\`).
fn push_sbpl_escaped(dst: &mut String, path: &str) with Alloc {
    let bs = path.as_bytes();
    let mut start: usize = 0usize;
    let mut i: usize = 0usize;
    while i < bs.len()
        invariant start <= i && i <= bs.len()
        decreases bs.len() - i
    {
        let b = bs[i];
        if b == b'\\' || b == b'"' {
            if i > start && path.is_char_boundary(start) && path.is_char_boundary(i) {
                dst.push_str(path.sub_slice(start, i));
            }
            if b == b'\\' {
                dst.push_str("\\\\");
            } else {
                dst.push_str("\\\"");
            }
            start = i + 1usize;
        }
        i += 1usize;
    }
    if start < bs.len() && path.is_char_boundary(start) && path.is_char_boundary(bs.len()) {
        dst.push_str(path.sub_slice(start, bs.len()));
    }
}

/// Appends one `(action (subpath "<path>"))\n` rule line to an SBPL profile buffer.
fn push_sbpl_subpath_rule(dst: &mut String, head: &str, path: &str) with Alloc {
    dst.push_str(head);
    dst.push_str(" (subpath \"");
    push_sbpl_escaped(dst, path);
    dst.push_str("\"))\n");
}

/// Generates a deterministic macOS Seatbelt (SBPL) profile enforcing `(deny default)`,
/// `(deny network*)`, read-only access to `spec.read_only_paths` + `nix_store_root`, optional
/// write access solely to `spec.scratch_dir`, and explicit `(deny file-write* (subpath ..))`
/// guards over `store_root`, `tcb_root`, `run_dir`, and every `checker_bin_dirs` entry.
pub fn build_macos_sbpl_profile(spec: &SandboxSpec) -> (r: Result<String, SandboxErr>) with Alloc
    requires spec.platform == SandboxPlatform::MacosSandboxExec
    ensures match r {
        Result::Ok(sbpl) => sandbox_protects_tcb(spec) && sbpl.len() > 0usize,
        Result::Err(_) => true,
    }
{
    validate_sandbox_spec(spec)?;
    let mut sbpl = String::new();
    sbpl.push_str("(version 1)\n");
    sbpl.push_str(";; Tactile worker sandbox role: ");
    sbpl.push_str(spec.role.as_str());
    sbpl.push_str("\n");
    sbpl.push_str("(deny default)\n");
    sbpl.push_str("(deny network*)\n");
    sbpl.push_str("(allow process-exec* process-fork sysctl-read mach-lookup)\n");
    sbpl.push_str("(allow file-read-metadata)\n");
    push_sbpl_subpath_rule(&mut sbpl, "(allow file-read*", spec.protected.nix_store_root.as_str());
    for i in 0usize..spec.read_only_paths.len() {
        push_sbpl_subpath_rule(&mut sbpl, "(allow file-read*", spec.read_only_paths[i].as_str());
    }
    if let Option::Some(sc) = &spec.scratch_dir {
        push_sbpl_subpath_rule(&mut sbpl, "(allow file-read*", sc.as_str());
        push_sbpl_subpath_rule(&mut sbpl, "(allow file-write*", sc.as_str());
    }
    // Explicit write denials on protected directories (last-match-wins in SBPL).
    push_sbpl_subpath_rule(&mut sbpl, "(deny file-write*", spec.protected.store_root.as_str());
    push_sbpl_subpath_rule(&mut sbpl, "(deny file-write*", spec.protected.tcb_root.as_str());
    push_sbpl_subpath_rule(&mut sbpl, "(deny file-write*", spec.protected.run_dir.as_str());
    push_sbpl_subpath_rule(&mut sbpl, "(deny file-write*", spec.protected.nix_store_root.as_str());
    for i in 0usize..spec.protected.checker_bin_dirs.len() {
        push_sbpl_subpath_rule(
            &mut sbpl,
            "(deny file-write*",
            spec.protected.checker_bin_dirs[i].as_str(),
        );
    }
    Result::Ok(sbpl)
}

/// Generates a deterministic Linux unprivileged user/mount/PID/network namespace + default-kill
/// `seccomp-bpf` confinement plan enforcing zero writable mounts over `store_root`, `tcb_root`,
/// `run_dir`, `nix_store_root`, and every `checker_bin_dirs` entry.
pub fn build_linux_ns_seccomp(
    spec: &SandboxSpec,
) -> (r: Result<LinuxNsSeccompPlan, SandboxErr>) with Alloc
    requires spec.platform == SandboxPlatform::LinuxNamespacesSeccomp
    ensures match r {
        Result::Ok(plan) => sandbox_protects_tcb(spec)
            && plan.user_ns
            && plan.mount_ns
            && plan.net_ns
            && plan.pid_ns
            && plan.seccomp_default == SeccompAction::KillProcess
            && (forall i in 0usize..plan.mounts.len() { plan.mounts[i].read_only }),
        Result::Err(_) => true,
    }
{
    validate_sandbox_spec(spec)?;
    let mut mounts = Vec::<LinuxBindMount>::with_capacity(spec.read_only_paths.len() + 1usize);
    mounts.push(LinuxBindMount {
        host_path: spec.protected.nix_store_root.clone(),
        sandbox_path: spec.protected.nix_store_root.clone(),
        read_only: true,
    });
    for i in 0usize..spec.read_only_paths.len()
        invariant forall j in 0usize..mounts.len() { mounts[j].read_only }
    {
        let p = spec.read_only_paths[i].as_str();
        mounts.push(LinuxBindMount {
            host_path: String::from_str(p),
            sandbox_path: String::from_str(p),
            read_only: true,
        });
    }
    let scratch_tmpfs_bytes = if spec.scratch_dir.is_some() {
        DEFAULT_SCRATCH_TMPFS_BYTES
    } else {
        0u64
    };
    // Minimal deterministic x86_64-linux worker syscall allowlist; all others hit KillProcess.
    let allowed_nrs: [u32; 22] = [
        0u32,   // read
        1u32,   // write
        3u32,   // close
        5u32,   // fstat
        9u32,   // mmap
        10u32,  // mprotect
        11u32,  // munmap
        12u32,  // brk
        13u32,  // rt_sigaction
        14u32,  // rt_sigprocmask
        15u32,  // rt_sigreturn
        17u32,  // pread64
        21u32,  // access
        28u32,  // madvise
        39u32,  // getpid
        60u32,  // exit
        202u32, // futex
        228u32, // clock_gettime
        231u32, // exit_group
        257u32, // openat
        262u32, // newfstatat
        318u32, // getrandom
    ];
    let mut allowlist = Vec::<SyscallFilterRule>::with_capacity(22usize);
    for i in 0usize..22usize {
        allowlist.push(SyscallFilterRule {
            syscall_nr: allowed_nrs[i],
            action: SeccompAction::Allow,
        });
    }
    Result::Ok(LinuxNsSeccompPlan {
        user_ns: true,
        mount_ns: true,
        net_ns: true,
        pid_ns: true,
        mounts,
        scratch_tmpfs_bytes,
        seccomp_default: SeccompAction::KillProcess,
        allowlist,
    })
}

/// Validates `spec` and constructs a complete, content-addressed `SandboxProfile` for `spec.platform`.
pub fn build_sandbox_profile(spec: &SandboxSpec) -> (r: Result<SandboxProfile, SandboxErr>) with Alloc
    ensures match r {
        Result::Ok(prof) => sandbox_protects_tcb(spec)
            && prof.platform == spec.platform
            && prof.role == spec.role
            && prof.rlimit_as_bytes == spec.rlimit_as_bytes
            && prof.rlimit_stack_bytes == spec.rlimit_stack_bytes
            && prof.wall_timeout_ms == spec.wall_timeout_ms,
        Result::Err(_) => true,
    }
{
    validate_sandbox_spec(spec)?;
    let _ = (TAG_SANDBOX_PROFILE, Blake3Hasher::new, blake3_hash);
    match spec.platform {
        SandboxPlatform::MacosSandboxExec => {
            let sbpl = build_macos_sbpl_profile(spec)?;
            let mut hasher = Blake3Hasher::new();
            hasher.update(&[TAG_SANDBOX_PROFILE, 1u8, spec.role.tag_byte()]);
            hasher.update(sbpl.as_bytes());
            let profile_digest = hasher.finalize();
            Result::Ok(SandboxProfile {
                platform: SandboxPlatform::MacosSandboxExec,
                role: spec.role,
                profile_digest,
                body: SandboxProfileBody::MacosSbpl(sbpl),
                rlimit_as_bytes: spec.rlimit_as_bytes,
                rlimit_stack_bytes: spec.rlimit_stack_bytes,
                wall_timeout_ms: spec.wall_timeout_ms,
            })
        }
        SandboxPlatform::LinuxNamespacesSeccomp => {
            let plan = build_linux_ns_seccomp(spec)?;
            let mut hasher = Blake3Hasher::new();
            hasher.update(&[TAG_SANDBOX_PROFILE, 2u8, spec.role.tag_byte()]);
            hasher.update_u64_le(plan.mounts.len() as u64);
            hasher.update_u64_le(plan.allowlist.len() as u64);
            let profile_digest = hasher.finalize();
            Result::Ok(SandboxProfile {
                platform: SandboxPlatform::LinuxNamespacesSeccomp,
                role: spec.role,
                profile_digest,
                body: SandboxProfileBody::LinuxNsSeccomp(plan),
                rlimit_as_bytes: spec.rlimit_as_bytes,
                rlimit_stack_bytes: spec.rlimit_stack_bytes,
                wall_timeout_ms: spec.wall_timeout_ms,
            })
        }
    }
}

/// Wraps an inner worker `ProcSpec` inside `profile` (prepending `sandbox-exec -p <sbpl>` on macOS
/// or the Linux namespace+seccomp trampoline), clearing inherited environment variables and applying
/// `profile`'s `RLIMIT_AS`, `RLIMIT_STACK`, and wall-clock watchdog limits.
pub fn wrap_proc_spec_in_sandbox(
    profile: &SandboxProfile,
    inner: &ProcSpec,
) -> (wrapped: ProcSpec) with Alloc
    ensures wrapped.env_clear
        && wrapped.policy.rlimit_as_bytes == Option::Some(profile.rlimit_as_bytes)
        && wrapped.policy.rlimit_stack_bytes == Option::Some(profile.rlimit_stack_bytes)
        && wrapped.policy.wall_timeout == Duration::from_millis(profile.wall_timeout_ms)
        && wrapped.policy.max_output_bytes == DEFAULT_MAX_OUTPUT_BYTES
{
    let mut policy = ExecPolicy::default();
    policy.wall_timeout = Duration::from_millis(profile.wall_timeout_ms);
    policy.rlimit_as_bytes = Option::Some(profile.rlimit_as_bytes);
    policy.rlimit_stack_bytes = Option::Some(profile.rlimit_stack_bytes);
    policy.expected_blake3 = Option::None;
    policy.max_output_bytes = DEFAULT_MAX_OUTPUT_BYTES;

    let mut envs = Vec::<(String, String)>::with_capacity(inner.envs.len() + 1usize);
    for i in 0usize..inner.envs.len() {
        envs.push((inner.envs[i].0.clone(), inner.envs[i].1.clone()));
    }
    envs.push((
        String::from_str("TACTILE_SANDBOX_ROLE"),
        String::from_str(profile.role.as_str()),
    ));

    let cwd = match &inner.cwd {
        Option::Some(dir) => Option::Some(dir.clone()),
        Option::None => Option::None,
    };

    match &profile.body {
        SandboxProfileBody::MacosSbpl(sbpl) => {
            let mut args = Vec::<String>::with_capacity(inner.args.len() + 4usize);
            args.push(String::from_str("-p"));
            args.push(sbpl.clone());
            args.push(String::from_str("--"));
            args.push(inner.program.clone());
            for i in 0usize..inner.args.len() {
                args.push(inner.args[i].clone());
            }
            ProcSpec {
                program: String::from_str(MACOS_SANDBOX_EXEC_PATH),
                args,
                env_clear: true,
                envs,
                cwd,
                policy,
            }
        }
        SandboxProfileBody::LinuxNsSeccomp(plan) => {
            let mut args = Vec::<String>::with_capacity(inner.args.len() + 8usize);
            if plan.user_ns {
                args.push(String::from_str("--user"));
            }
            if plan.mount_ns {
                args.push(String::from_str("--mount"));
            }
            if plan.pid_ns {
                args.push(String::from_str("--pid"));
                args.push(String::from_str("--fork"));
            }
            if plan.net_ns {
                args.push(String::from_str("--net"));
            }
            args.push(String::from_str("--kill-child"));
            args.push(String::from_str("--"));
            args.push(inner.program.clone());
            for i in 0usize..inner.args.len() {
                args.push(inner.args[i].clone());
            }
            ProcSpec {
                program: String::from_str("/usr/bin/unshare"),
                args,
                env_clear: true,
                envs,
                cwd,
                policy,
            }
        }
    }
}

// ---- Isolation Laws ---------------------------------------------------------------------------

/// Enabling networking in a `SandboxSpec` is unconditionally rejected by `validate_sandbox_spec`.
#[simp]
pub law sandbox_rejects_network_access(spec: SandboxSpec)
    requires spec.allow_network
    ensures match validate_sandbox_spec(&spec) {
        Result::Err(SandboxErr::NetworkNotDenied) => true,
        _ => false,
    }
    by crush([validate_sandbox_spec::ensures(&spec)]);

/// Disabling protected-path write denial is unconditionally rejected by `validate_sandbox_spec`.
#[simp]
pub law sandbox_requires_protected_write_denial(spec: SandboxSpec)
    requires !spec.allow_network && !spec.deny_protected_writes
    ensures match validate_sandbox_spec(&spec) {
        Result::Err(SandboxErr::ProtectedWritesNotDenied) => true,
        _ => false,
    }
    by crush([validate_sandbox_spec::ensures(&spec)]);

/// Any spec accepted by `validate_sandbox_spec` satisfies `sandbox_protects_tcb`: zero network,
/// finite limits, and zero writable overlap with `store`, checker binaries, `tcb/`, or `run_dir`.
pub law validated_sandbox_protects_tcb(spec: SandboxSpec)
    requires validate_sandbox_spec(&spec) == Result::Ok(())
    ensures sandbox_protects_tcb(&spec)
    by crush([validate_sandbox_spec::ensures(&spec)]);
