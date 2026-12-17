//! bring-up host OS runtime bindings (`seeds/bringup/std/os.tl`).
//!
//! Written strictly in the bring-up subset:
//! - zero `#[derive]`, zero `comptime`, zero effect rows, zero reserved `extern` keyword;
//! - imports the minimal C runtime ABI (`tl_os_*`) via `#[ffi("...")]` so the compiler parses and links every host file, env, arg, clock, and child
//!   process call identically through the stage-2 == stage-3 fixed point.

use crate::core::{Copy, Eq, Option, Result, View, u64_to_usize, usize_to_u64};
use crate::vec::Vec;

// ---- Target & Error Enumerations --------------------------------------------------------------------

/// Supported native compilation targets for seeds (`seeds/lock.toml`).
pub enum HostTarget {
    /// Apple Silicon macOS (A64 Mach-O).
    Aarch64Macos,
    /// x86-64 Linux (ELF).
    X86_64Linux,
    /// ARM64 Linux (ELF).
    Aarch64Linux,
    /// Unrecognized runtime target code.
    Unknown,
}

impl Copy for HostTarget {}

impl Eq for HostTarget {
    fn eq(&self, other: &HostTarget) -> bool {
        match (*self, *other) {
            (HostTarget::Aarch64Macos, HostTarget::Aarch64Macos) => true,
            (HostTarget::X86_64Linux, HostTarget::X86_64Linux) => true,
            (HostTarget::Aarch64Linux, HostTarget::Aarch64Linux) => true,
            (HostTarget::Unknown, HostTarget::Unknown) => true,
            _ => false,
        }
    }
}

/// Host operating system error returned by file and process wrappers.
pub enum OsErr {
    /// Target path or environment variable does not exist.
    NotFound,
    /// Filesystem read or write failed.
    IoFailed,
    /// Child process creation or wait failed.
    SpawnFailed,
    /// Unclassified OS error code.
    Other(u64),
}

impl Copy for OsErr {}

impl Eq for OsErr {
    fn eq(&self, other: &OsErr) -> bool {
        match (*self, *other) {
            (OsErr::NotFound, OsErr::NotFound) => true,
            (OsErr::IoFailed, OsErr::IoFailed) => true,
            (OsErr::SpawnFailed, OsErr::SpawnFailed) => true,
            (OsErr::Other(a), OsErr::Other(b)) => a == b,
            _ => false,
        }
    }
}

/// Captured output and exit status of a synchronous child command invocation.
pub struct CmdResult {
    /// Process exit code (`0` on clean exit).
    pub exit_code: u64,
    /// Captured standard output bytes.
    pub stdout: Vec<u8>,
    /// Captured standard error bytes.
    pub stderr: Vec<u8>,
}

// ---- Low-Level Runtime FFI Declarations (`runtime/` ABI) --------------------------------------------

/// Returns process argument count (`argc`).
#[ffi("tl_os_argc")]
pub fn tl_os_argc() -> u64;

/// Copies argument `idx` into `out`, returning non-zero on success.
#[ffi("tl_os_argv_get")]
pub fn tl_os_argv_get(idx: u64, out: &mut Vec<u8>) -> u64;

/// Looks up environment variable `name` into `out`, returning non-zero iff set.
#[ffi("tl_os_env_get")]
pub fn tl_os_env_get(name: View<u8>, out: &mut Vec<u8>) -> u64;

/// Returns host target tag (`0` = `aarch64-macos`, `1` = `x86_64-linux`, `2` = `aarch64-linux`).
#[ffi("tl_os_host_target")]
pub fn tl_os_host_target() -> u64;

/// Returns host logical CPU count.
#[ffi("tl_os_cpu_count")]
pub fn tl_os_cpu_count() -> u64;

/// Writes the current executable path into `out`, returning non-zero on success.
#[ffi("tl_os_exe_path")]
pub fn tl_os_exe_path(out: &mut Vec<u8>) -> u64;

/// Returns monotonic clock nanoseconds for build telemetry.
#[ffi("tl_os_time_ns")]
pub fn tl_os_time_ns() -> u64;

/// Reads whole file at `path` into `out`, returning non-zero on success.
#[ffi("tl_os_read_file")]
pub fn tl_os_read_file(path: View<u8>, out: &mut Vec<u8>) -> u64;

/// Writes `data` atomically or sequentially to `path`, returning non-zero on success.
#[ffi("tl_os_write_file")]
pub fn tl_os_write_file(path: View<u8>, data: View<u8>) -> u64;

/// Returns non-zero iff `path` exists.
#[ffi("tl_os_file_exists")]
pub fn tl_os_file_exists(path: View<u8>) -> u64;

/// Returns non-zero iff `path` is a directory.
#[ffi("tl_os_is_dir")]
pub fn tl_os_is_dir(path: View<u8>) -> u64;

/// Creates directory `path` and missing parents, returning non-zero on success.
#[ffi("tl_os_mkdir_p")]
pub fn tl_os_mkdir_p(path: View<u8>) -> u64;

/// Unlinks file `path`, returning non-zero on success.
#[ffi("tl_os_remove_file")]
pub fn tl_os_remove_file(path: View<u8>) -> u64;

/// Canonicalizes `path` into `out`, returning non-zero on success.
#[ffi("tl_os_realpath")]
pub fn tl_os_realpath(path: View<u8>, out: &mut Vec<u8>) -> u64;

/// Lists `.tl` files recursively under `path` (newline-separated) into `out`.
#[ffi("tl_os_list_tl_files")]
pub fn tl_os_list_tl_files(path: View<u8>, out: &mut Vec<u8>) -> u64;

/// Writes `data` to stdout, returning non-zero on full write.
#[ffi("tl_os_write_stdout")]
pub fn tl_os_write_stdout(data: View<u8>) -> u64;

/// Writes `data` to stderr, returning non-zero on full write.
#[ffi("tl_os_write_stderr")]
pub fn tl_os_write_stderr(data: View<u8>) -> u64;

/// Reads one line from stdin into `out`, returning non-zero before EOF.
#[ffi("tl_os_read_stdin_line")]
pub fn tl_os_read_stdin_line(out: &mut Vec<u8>) -> u64;

/// Reads `n` exact bytes from stdin into `out`, returning non-zero on full read.
#[ffi("tl_os_read_stdin_exact")]
pub fn tl_os_read_stdin_exact(n: u64, out: &mut Vec<u8>) -> u64;

/// Spawns a child process from NUL-delimited `argv_nul`, returning its PID (or `0` on failure).
#[ffi("tl_os_spawn_cmd")]
pub fn tl_os_spawn_cmd(argv_nul: View<u8>) -> u64;

/// Waits for child `pid`, returning its exit status code.
#[ffi("tl_os_wait_pid")]
pub fn tl_os_wait_pid(pid: u64) -> u64;

/// Runs NUL-delimited `argv_nul` synchronously, capturing stdout and stderr.
#[ffi("tl_os_run_cmd_capture")]
pub fn tl_os_run_cmd_capture(
    argv_nul: View<u8>,
    out_stdout: &mut Vec<u8>,
    out_stderr: &mut Vec<u8>,
) -> u64;

/// Terminates the process immediately with `code`.
#[ffi("tl_os_exit")]
pub fn tl_os_exit(code: u64) -> !;

// ---- Ergonomic OS Wrappers -------------------------------------------------------------------

/// Returns the number of CLI arguments (`argc`).
pub fn argc() -> usize {
    u64_to_usize(tl_os_argc())
}

/// Returns CLI argument `idx`, or `Option::None` if `idx >= argc()`.
pub fn arg(idx: usize) -> Option<Vec<u8>> {
    let mut out: Vec<u8> = Vec::new();
    if tl_os_argv_get(usize_to_u64(idx), &mut out) != 0u64 {
        Option::Some(out)
    } else {
        Option::None
    }
}

/// Returns the value of environment variable `name`, or `Option::None` if unset.
pub fn env_get(name: View<u8>) -> Option<Vec<u8>> {
    let mut out: Vec<u8> = Vec::new();
    if tl_os_env_get(name, &mut out) != 0u64 {
        Option::Some(out)
    } else {
        Option::None
    }
}

/// Detects the current native compilation host target.
pub fn host_target() -> HostTarget {
    let tag: u64 = tl_os_host_target();
    if tag == 0u64 {
        HostTarget::Aarch64Macos
    } else if tag == 1u64 {
        HostTarget::X86_64Linux
    } else if tag == 2u64 {
        HostTarget::Aarch64Linux
    } else {
        HostTarget::Unknown
    }
}

/// Returns the host CPU thread count (at least `1`).
pub fn cpu_count() -> usize {
    let n: usize = u64_to_usize(tl_os_cpu_count());
    if n == 0usize { 1usize } else { n }
}

/// Returns the path to the currently running executable.
pub fn exe_path() -> Result<Vec<u8>, OsErr> {
    let mut out: Vec<u8> = Vec::new();
    if tl_os_exe_path(&mut out) != 0u64 {
        Result::Ok(out)
    } else {
        Result::Err(OsErr::IoFailed)
    }
}

/// Returns monotonic clock nanoseconds.
pub fn monotonic_time_ns() -> u64 {
    tl_os_time_ns()
}

/// Reads the entire file at `path`.
pub fn read_file(path: View<u8>) -> Result<Vec<u8>, OsErr> {
    let mut out: Vec<u8> = Vec::new();
    if tl_os_read_file(path, &mut out) != 0u64 {
        Result::Ok(out)
    } else if tl_os_file_exists(path) == 0u64 {
        Result::Err(OsErr::NotFound)
    } else {
        Result::Err(OsErr::IoFailed)
    }
}

/// Writes `data` to `path`.
pub fn write_file(path: View<u8>, data: View<u8>) -> Result<(), OsErr> {
    if tl_os_write_file(path, data) != 0u64 {
        Result::Ok(())
    } else {
        Result::Err(OsErr::IoFailed)
    }
}

/// Returns `true` iff `path` exists on disk.
pub fn file_exists(path: View<u8>) -> bool {
    tl_os_file_exists(path) != 0u64
}

/// Returns `true` iff `path` is a directory.
pub fn is_dir(path: View<u8>) -> bool {
    tl_os_is_dir(path) != 0u64
}

/// Creates directory `path` and missing parent directories.
pub fn mkdir_p(path: View<u8>) -> Result<(), OsErr> {
    if tl_os_mkdir_p(path) != 0u64 { Result::Ok(()) } else { Result::Err(OsErr::IoFailed) }
}

/// Removes file `path`.
pub fn remove_file(path: View<u8>) -> Result<(), OsErr> {
    if tl_os_remove_file(path) != 0u64 { Result::Ok(()) } else { Result::Err(OsErr::IoFailed) }
}

/// Resolves canonical absolute path of `path`.
pub fn realpath(path: View<u8>) -> Result<Vec<u8>, OsErr> {
    let mut out: Vec<u8> = Vec::new();
    if tl_os_realpath(path, &mut out) != 0u64 {
        Result::Ok(out)
    } else {
        Result::Err(OsErr::NotFound)
    }
}

/// Lists `.tl` source files under `path` as newline-separated paths.
pub fn list_tl_files(path: View<u8>) -> Vec<u8> {
    let mut out: Vec<u8> = Vec::new();
    let _ = tl_os_list_tl_files(path, &mut out);
    out
}

/// Writes `data` to stdout, returning `true` on success.
pub fn write_stdout(data: View<u8>) -> bool {
    tl_os_write_stdout(data) != 0u64
}

/// Writes `data` to stderr, returning `true` on success.
pub fn write_stderr(data: View<u8>) -> bool {
    tl_os_write_stderr(data) != 0u64
}

/// Reads one line from stdin, returning `Option::None` on EOF.
pub fn read_stdin_line() -> Option<Vec<u8>> {
    let mut out: Vec<u8> = Vec::new();
    if tl_os_read_stdin_line(&mut out) != 0u64 { Option::Some(out) } else { Option::None }
}

/// Reads `count` exact bytes from stdin.
pub fn read_stdin_exact(count: usize) -> Option<Vec<u8>> {
    let mut out: Vec<u8> = Vec::new();
    if tl_os_read_stdin_exact(usize_to_u64(count), &mut out) != 0u64 {
        Option::Some(out)
    } else {
        Option::None
    }
}

/// Spawns child process from NUL-delimited `argv_nul`, returning its PID.
pub fn spawn_cmd(argv_nul: View<u8>) -> Result<u64, OsErr> {
    let pid: u64 = tl_os_spawn_cmd(argv_nul);
    if pid != 0u64 { Result::Ok(pid) } else { Result::Err(OsErr::SpawnFailed) }
}

/// Waits for child `pid`, returning its exit code.
pub fn wait_pid(pid: u64) -> u64 {
    tl_os_wait_pid(pid)
}

/// Runs NUL-delimited `argv_nul` synchronously, capturing stdout and stderr.
pub fn run_capture(argv_nul: View<u8>) -> CmdResult {
    let mut so: Vec<u8> = Vec::new();
    let mut se: Vec<u8> = Vec::new();
    let rc: u64 = tl_os_run_cmd_capture(argv_nul, &mut so, &mut se);
    CmdResult { exit_code: rc, stdout: so, stderr: se }
}

/// Exits the process with `code`.
pub fn exit_process(code: u64) -> ! {
    tl_os_exit(code)
}
