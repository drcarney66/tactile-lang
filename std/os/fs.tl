//! File system access over pinned `open`/`openat`/`fstat`/`close`/`read`/`write` syscalls
//! (`std/os/fs.tl`).
//!
//! Binds the pinned `tcb/spec/abi/syscall` file contracts (`"openat"`, `"open"` on x86-64, `"fstat"`)
//! by refinement (`weakens_syscall`) and provides owned `File` handles with
//! `Drop` (`effect E = World`), whole-file `read`/`read_to_string`/`write`, and crash-safe atomic
//! replacement `write_atomic`. All trait impls are written by hand without `#[derive]`.

use crate::alloc::alloc::Alloc;
use crate::alloc::string::String;
use crate::alloc::vec::Vec;
use crate::clone::Clone;
use crate::default::Default;
use crate::mem::{Drop, drop, size_of};
use crate::os::io::{
    EEXIST, EIO, EINVAL, ENOMEM, Fd, OsError, close as io_close, fill_random, read as io_read,
    write as io_write, write_all,
};
use lang::array::splat;
use lang::bool::bool;
use lang::char::char;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::ghost_num::{Int, Prop};
use lang::int::{i32, i64, isize, u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use lang::world::World;
use tactics_api::attrs::simp;
use tcb::spec::abi::import::MemRange;
use tcb::spec::abi::repr::{MemView, read_mem_slice};
use tcb::spec::abi::syscall::{
    SyscallArgs, SyscallKey, fixed_buf_ens, is_syscall_err, mem_unchanged_outside, pinned_syscall,
    weakens_syscall,
};

// ---- Linux/POSIX openat constants -------------------------------------------------------------------

/// Sentinel `dirfd` telling `openat` to resolve relative paths against the current working directory.
pub const AT_FDCWD: i32 = -100i32;

/// Open for reading only (`O_RDONLY`).
pub const O_RDONLY: u32 = 0u32;
/// Open for writing only (`O_WRONLY`).
pub const O_WRONLY: u32 = 1u32;
/// Open for reading and writing (`O_RDWR`).
pub const O_RDWR: u32 = 2u32;
/// Create the file if it does not exist (`O_CREAT`).
pub const O_CREAT: u32 = 0o100u32;
/// Fail with `EEXIST` if combined with `O_CREAT` and the file already exists (`O_EXCL`).
pub const O_EXCL: u32 = 0o200u32;
/// Truncate an existing file to zero length upon open (`O_TRUNC`).
pub const O_TRUNC: u32 = 0o1000u32;
/// Append every write to the current end of file (`O_APPEND`).
pub const O_APPEND: u32 = 0o2000u32;
/// Close descriptor automatically on `exec` (`O_CLOEXEC`).
pub const O_CLOEXEC: u32 = 0o2000000u32;

/// Default creation permission mode `0o644` (`rw-r--r--`).
pub const DEFAULT_FILE_MODE: u32 = 0o644u32;

/// Default directory creation permission mode `0o755` (`rwxr-xr-x`).
pub const DEFAULT_DIR_MODE: u32 = 0o755u32;

/// Byte size of the Linux `struct stat` out-buffer pinned in `tcb/spec/abi/syscall.tl` (`144`).
pub const RAW_STAT_BYTES: usize = 144usize;

// ---- `OpenFlags`, `RawStat`, `Metadata`, and owned `File` -------------------------------------------

/// Bitmask of file-open mode and creation flags passed to `open_with`.
pub struct OpenFlags {
    /// Raw OS open-flag bitmask (`O_*`).
    pub bits: u32,
}

impl Copy for OpenFlags {
    open(pub) fn copy(&self) -> (r: OpenFlags)
        ensures r == *self
    {
        OpenFlags { bits: self.bits }
    }
}

impl Clone for OpenFlags {
    open(pub) fn clone(&self) -> (c: OpenFlags)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for OpenFlags {
    open(pub) fn eq(&self, other: &OpenFlags) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.bits == other.bits
    }
    law eq_spec(a, b) by crush([OpenFlags::eq]);
}

impl Default for OpenFlags {
    open(pub) fn default() -> (f: OpenFlags)
        ensures f.bits == (O_RDONLY | O_CLOEXEC)
    {
        OpenFlags::read_only()
    }
}

impl OpenFlags {
    /// Read-only flags with `O_CLOEXEC` set.
    pub open(pub) fn read_only() -> (f: OpenFlags)
        ensures f.bits == (O_RDONLY | O_CLOEXEC)
    {
        OpenFlags { bits: O_RDONLY | O_CLOEXEC }
    }

    /// Write-only create-or-truncate flags with `O_CLOEXEC` set.
    pub open(pub) fn create_trunc() -> (f: OpenFlags)
        ensures f.bits == (((O_WRONLY | O_CREAT) | O_TRUNC) | O_CLOEXEC)
    {
        OpenFlags { bits: ((O_WRONLY | O_CREAT) | O_TRUNC) | O_CLOEXEC }
    }

    /// Exclusive write-only creation flags (`O_CREAT | O_EXCL`) with `O_CLOEXEC` set.
    pub open(pub) fn create_new() -> (f: OpenFlags)
        ensures f.bits == (((O_WRONLY | O_CREAT) | O_EXCL) | O_CLOEXEC)
    {
        OpenFlags { bits: ((O_WRONLY | O_CREAT) | O_EXCL) | O_CLOEXEC }
    }

    /// Append-only create-if-missing flags with `O_CLOEXEC` set.
    pub open(pub) fn append() -> (f: OpenFlags)
        ensures f.bits == (((O_WRONLY | O_CREAT) | O_APPEND) | O_CLOEXEC)
    {
        OpenFlags { bits: ((O_WRONLY | O_CREAT) | O_APPEND) | O_CLOEXEC }
    }
}

/// Raw 144-byte `fstat` kernel out-buffer matching `tcb/spec/abi/syscall.tl`'s `SyscallKey::Fstat`.
#[repr(C)]
pub struct RawStat {
    /// Uninterpreted 144-byte kernel `struct stat` payload.
    pub raw: [u8; 144],
}

impl Copy for RawStat {
    fn copy(&self) -> (r: RawStat)
        ensures r == *self
    {
        RawStat { raw: self.raw.copy() }
    }
}

impl Clone for RawStat {
    fn clone(&self) -> (c: RawStat)
        ensures c == *self
    {
        self.copy()
    }
}

impl Default for RawStat {
    fn default() -> (s: RawStat)
        ensures forall i in 0usize..144usize { s.raw[i] == 0u8 }
    {
        RawStat { raw: splat::<u8, 144>(0u8) }
    }
}

/// Decoded file metadata returned by `fstat` and `File::metadata`.
pub struct Metadata {
    /// File size in bytes.
    pub size: u64,
    /// Raw POSIX mode bits (file type plus permission bits).
    pub mode: u32,
    /// Whether the inode is a regular file.
    pub is_file: bool,
    /// Whether the inode is a directory.
    pub is_dir: bool,
    /// Last modification timestamp seconds since Unix epoch.
    pub mtime_sec: i64,
    /// Sub-second nanoseconds component of modification timestamp.
    pub mtime_nsec: i64,
}

impl Copy for Metadata {
    open(pub) fn copy(&self) -> (r: Metadata)
        ensures r == *self
    {
        Metadata {
            size: self.size,
            mode: self.mode,
            is_file: self.is_file,
            is_dir: self.is_dir,
            mtime_sec: self.mtime_sec,
            mtime_nsec: self.mtime_nsec,
        }
    }
}

impl Clone for Metadata {
    open(pub) fn clone(&self) -> (c: Metadata)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for Metadata {
    open(pub) fn eq(&self, other: &Metadata) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.size == other.size
            && self.mode == other.mode
            && self.is_file == other.is_file
            && self.is_dir == other.is_dir
            && self.mtime_sec == other.mtime_sec
            && self.mtime_nsec == other.mtime_nsec
    }
    law eq_spec(a, b) by crush([Metadata::eq]);
}

/// Owned operating-system file handle that closes its descriptor on `Drop` (`effect E = World`).
pub struct File {
    fd: Fd,
}

impl Drop for File {
    effect E = World;

    fn drop(self) with World {
        let _ = io_close(self.fd);
    }
}

impl File {
    /// Wraps an already-open `Fd` into an owned `File`.
    pub open fn from_fd(fd: Fd) -> (f: File)
        ensures f.as_fd() == fd
    {
        File { fd }
    }

    /// Borrows the underlying `Fd` without transferring ownership.
    pub open fn as_fd(&self) -> (fd: Fd) {
        self.fd
    }

    /// Opens an existing file at `path` for reading.
    pub fn open(path: &str) -> (r: Result<File, OsError>) with World + Alloc
        ensures match r {
            Result::Ok(_) => true,
            Result::Err(e) => e.raw_errno() > 0i32,
        }
    {
        let fd = open(path.as_bytes())?;
        Result::Ok(File { fd })
    }

    /// Creates or truncates a file at `path` for writing.
    pub fn create(path: &str) -> (r: Result<File, OsError>) with World + Alloc
        ensures match r {
            Result::Ok(_) => true,
            Result::Err(e) => e.raw_errno() > 0i32,
        }
    {
        let fd = open_with(path.as_bytes(), OpenFlags::create_trunc(), DEFAULT_FILE_MODE)?;
        Result::Ok(File { fd })
    }

    /// Reads up to `buf.len()` bytes from `self` into `buf`.
    pub fn read(&mut self, buf: &mut [u8]) -> (r: Result<usize, OsError>) with World
        requires (buf.len() as Int) <= (i64::MAX as Int)
        ensures match r {
            Result::Ok(n) => n <= buf.len(),
            Result::Err(_) => true,
        }
    {
        io_read(self.fd, buf)
    }

    /// Writes up to `bytes.len()` bytes from `bytes` to `self`.
    pub fn write(&mut self, bytes: &[u8]) -> (r: Result<usize, OsError>) with World
        requires (bytes.len() as Int) <= (i64::MAX as Int)
        ensures match r {
            Result::Ok(n) => n <= bytes.len(),
            Result::Err(_) => true,
        }
    {
        io_write(self.fd, bytes)
    }

    /// Writes every byte of `bytes` to `self`, retrying short writes and `EINTR`.
    pub fn write_all(&mut self, bytes: &[u8]) -> (r: Result<(), OsError>) with World + div
        requires (bytes.len() as Int) <= (i64::MAX as Int)
        ensures match r {
            Result::Ok(()) => true,
            Result::Err(e) => e.raw_errno() > 0i32,
        }
    {
        write_all(self.fd, bytes)
    }

    /// Queries inode metadata for `self` via `fstat`.
    pub fn metadata(&self) -> (r: Result<Metadata, OsError>) with World
        ensures match r {
            Result::Ok(_) => true,
            Result::Err(e) => e.raw_errno() > 0i32,
        }
    {
        fstat(self.fd)
    }
}

// ---- Pinned `#[syscall("..")]` filesystem bindings (`tcb/spec/abi/syscall.tl`) ----------------------

/// Opens NUL-terminated path `path_z` relative to `dirfd` (`SyscallKey::Openat`).
///
/// Refines `tcb/spec/abi/syscall::pinned_syscall(SyscallKey::Openat)`.
#[syscall("openat")]
pub fn sys_openat(dirfd: i32, path_z: *const u8, flags: u32, mode: u32) -> (fd: i32) with World
    requires !path_z.is_null()
    ensures fd < 0i32 || fd <= i32::MAX;

/// Legacy x86-64 `open` syscall over NUL-terminated `path_z` (`SyscallKey::Open`; unavailable on
/// Linux AArch64 where `linux_syscall_nr(ObjArch::A64, SyscallKey::Open) == None`).
#[cfg(target_arch = "x86_64")]
#[syscall("open")]
pub fn sys_open(path_z: *const u8, flags: u32, mode: u32) -> (fd: i32) with World
    requires !path_z.is_null()
    ensures fd < 0i32 || fd <= i32::MAX;

/// Queries raw 144-byte kernel `stat` metadata for descriptor `fd` (`SyscallKey::Fstat`).
///
/// Refines `tcb/spec/abi/syscall::pinned_syscall(SyscallKey::Fstat)`.
#[syscall("fstat")]
pub fn sys_fstat(fd: i32, statbuf: &mut RawStat) -> (rc: i32) with World
    ensures rc == 0i32 || rc < 0i32;

/// Ghost answer witness for `ffi_mkdirat`.
ghost fn ffi_mkdirat_answer(_dirfd: i32, _path_z: *const u8, _mode: u32) -> (rc: i32)
    ensures rc == 0i32 || rc < 0i32
{
    0i32
}

/// Creates directory `path_z` relative to `dirfd` with `mode`, returning `0` or `-errno`.
#[ffi("__tl_rt_mkdirat", satisfied_by = ffi_mkdirat_answer)]
fn ffi_mkdirat(dirfd: i32, path_z: *const u8, mode: u32) -> (rc: i32) with World
    requires !path_z.is_null()
    ensures rc == 0i32 || rc < 0i32;

/// Ghost answer witness for `ffi_unlinkat`.
ghost fn ffi_unlinkat_answer(_dirfd: i32, _path_z: *const u8, _flags: u32) -> (rc: i32)
    ensures rc == 0i32 || rc < 0i32
{
    0i32
}

/// Unlinks `path_z` relative to `dirfd`, returning `0` or `-errno`.
#[ffi("__tl_rt_unlinkat", satisfied_by = ffi_unlinkat_answer)]
fn ffi_unlinkat(dirfd: i32, path_z: *const u8, flags: u32) -> (rc: i32) with World
    requires !path_z.is_null()
    ensures rc == 0i32 || rc < 0i32;

/// Ghost answer witness for `ffi_renameat`.
ghost fn ffi_renameat_answer(
    _old_dirfd: i32,
    _old_z: *const u8,
    _new_dirfd: i32,
    _new_z: *const u8,
) -> (rc: i32)
    ensures rc == 0i32 || rc < 0i32
{
    0i32
}

/// Atomically renames `old_z` to `new_z` relative to their directory descriptors, returning `0` or `-errno`.
#[ffi("__tl_rt_renameat", satisfied_by = ffi_renameat_answer)]
fn ffi_renameat(
    old_dirfd: i32,
    old_z: *const u8,
    new_dirfd: i32,
    new_z: *const u8,
) -> (rc: i32) with World
    requires !old_z.is_null() && !new_z.is_null()
    ensures rc == 0i32 || rc < 0i32;

/// POSIX `ERANGE` (`34`): output buffer too small for directory listing.
const ERANGE_NEG: isize = -34isize;

/// Ghost answer witness for `ffi_rt_readdir`.
ghost fn ffi_rt_readdir_answer(_path_z: *const u8, buf: &mut [u8]) -> (n: isize)
    requires !_path_z.is_null() && (buf.len() as Int) <= (i64::MAX as Int)
    ensures (n as Int) <= (buf.len() as Int)
{
    0isize
}

/// Lists directory `path_z` as NUL-terminated `D<name>\0` / `F<name>\0` records into `buf`,
/// returning total bytes written or `-errno` (`-34` / `ERANGE` if `buf` is too small).
#[ffi("__tl_rt_readdir", satisfied_by = ffi_rt_readdir_answer)]
fn ffi_rt_readdir(path_z: *const u8, buf: &mut [u8]) -> (n: isize) with World
    requires !path_z.is_null() && (buf.len() as Int) <= (i64::MAX as Int)
    ensures (n as Int) <= (buf.len() as Int);

// ---- Internal path, errno, and stat-decoding helpers ------------------------------------------------

/// POSIX `S_IFMT` file-type mask (`0o170000`).
const S_IFMT: u32 = 0o170000u32;
/// POSIX `S_IFREG` regular-file bit pattern (`0o100000`).
const S_IFREG: u32 = 0o100000u32;
/// POSIX `S_IFDIR` directory bit pattern (`0o040000`).
const S_IFDIR: u32 = 0o040000u32;

/// Decodes a negative `i32` syscall return into an `OsError`.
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

/// Decodes a negative `isize` runtime return into an `OsError`.
fn decode_neg_isize_err(n: isize) -> (e: OsError)
    requires n < 0isize
    ensures e.raw_errno() > 0i32
{
    if n >= -4095isize {
        OsError::from_neg_isize(n)
    } else {
        OsError::from_errno(EIO)
    }
}

/// Lexicographic unsigned-byte `<` comparison over two UTF-8 strings.
fn dir_name_lt(a: &str, b: &str) -> bool {
    let ab = a.as_bytes();
    let bb = b.as_bytes();
    let n = if ab.len() < bb.len() { ab.len() } else { bb.len() };
    for i in 0usize..n {
        if ab[i] != bb[i] {
            return ab[i] < bb[i];
        }
    }
    ab.len() < bb.len()
}

/// Restores the max-heap invariant on `entries[root..end]` ordered by entry name.
fn sift_down_dir_entries(entries: &mut Vec<(String, bool)>, start: usize, end: usize) {
    let mut root = start;
    while (root * 2usize) + 1usize < end
        decreases end - root
    {
        let left = (root * 2usize) + 1usize;
        let right = left + 1usize;
        let mut largest = root;
        if dir_name_lt(entries[largest].0.as_str(), entries[left].0.as_str()) {
            largest = left;
        }
        if right < end && dir_name_lt(entries[largest].0.as_str(), entries[right].0.as_str()) {
            largest = right;
        }
        if largest == root {
            break;
        }
        entries.swap(root, largest);
        root = largest;
    }
}

/// Deterministically sorts `(name, is_dir)` directory entries in ascending byte order (in-place heapsort).
fn sort_dir_entries(entries: &mut Vec<(String, bool)>) {
    let n = entries.len();
    if n <= 1usize {
        return;
    }
    let mut start = n / 2usize;
    while start > 0usize
        decreases start
    {
        start -= 1usize;
        sift_down_dir_entries(entries, start, n);
    }
    let mut end = n;
    while end > 1usize
        decreases end
    {
        end -= 1usize;
        entries.swap(0usize, end);
        sift_down_dir_entries(entries, 0usize, end);
    }
}

/// Validates that `path` contains no embedded NUL bytes and builds a NUL-terminated buffer.
fn make_c_path(path: &[u8]) -> (r: Result<Vec<u8>, OsError>) with Alloc
    ensures match r {
        Result::Ok(buf) => buf.len() == path.len() + 1usize,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    let max_len: usize = isize::MAX.cast_unsigned();
    if path.len() >= max_len {
        return Result::Err(OsError::from_errno(EINVAL));
    }
    for i in 0usize..path.len()
        invariant forall j in 0usize..i { path[j] != 0u8 }
    {
        if path[i] == 0u8 {
            return Result::Err(OsError::from_errno(EINVAL));
        }
    }
    let mut buf = Vec::<u8>::with_capacity(path.len() + 1usize);
    buf.extend_from_slice(path);
    buf.push(0u8);
    Result::Ok(buf)
}

/// Decodes a little-endian `u32` at byte offset `off` within a 144-byte `RawStat` payload.
fn read_u32_le(raw: &[u8; 144], off: usize) -> u32
    requires off + 4usize <= 144usize
{
    let b0: u32 = raw[off] as u32;
    let b1: u32 = (raw[off + 1usize] as u32) << 8u32;
    let b2: u32 = (raw[off + 2usize] as u32) << 16u32;
    let b3: u32 = (raw[off + 3usize] as u32) << 24u32;
    ((b0 | b1) | b2) | b3
}

/// Decodes a little-endian `u64` at byte offset `off` within a 144-byte `RawStat` payload.
fn read_u64_le(raw: &[u8; 144], off: usize) -> u64
    requires off + 8usize <= 144usize
{
    let lo: u64 = read_u32_le(raw, off) as u64;
    let hi: u64 = (read_u32_le(raw, off + 4usize) as u64) << 32u32;
    lo | hi
}

/// Extracts `st_mode` from a Linux x86-64 `struct stat` payload (offset `24`).
#[cfg(target_arch = "x86_64")]
fn decode_raw_stat_mode(raw: &[u8; 144]) -> u32 {
    read_u32_le(raw, 24usize)
}

/// Extracts `st_mode` from a Linux AArch64 (`asm-generic/stat.h`) `struct stat` payload (offset `16`).
#[cfg(not(target_arch = "x86_64"))]
fn decode_raw_stat_mode(raw: &[u8; 144]) -> u32 {
    read_u32_le(raw, 16usize)
}

/// Lowercase ASCII hex digit for a 4-bit nibble (`0..16`).
fn hex_nibble_lower(n: u8) -> (ch: u8)
    requires n < 16u8
    ensures ch <= 0x7fu8
{
    if n < 10u8 {
        b'0' + n
    } else {
        b'a' + (n - 10u8)
    }
}

/// Builds a sibling temporary path `<path>.tmp.<hex16>` using `nonce`.
fn make_atomic_tmp_path(path: &str, nonce: &[u8; 8]) -> (r: Result<String, OsError>) with Alloc
    ensures match r {
        Result::Ok(_) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    let max_len: usize = isize::MAX.cast_unsigned();
    if path.len() > (max_len - 21usize) {
        return Result::Err(OsError::from_errno(EINVAL));
    }
    let mut s = String::with_capacity(path.len() + 21usize);
    s.push_str(path);
    s.push_str(".tmp.");
    for i in 0usize..8usize
        invariant s.len() == path.len() + 5usize + (i * 2usize)
    {
        let b = nonce[i];
        let hi = hex_nibble_lower((b >> 4u32) & 0x0fu8);
        let lo = hex_nibble_lower(b & 0x0fu8);
        s.push(hi as char);
        s.push(lo as char);
    }
    Result::Ok(s)
}

// ---- High-level filesystem API ----------------------------------------------------------------------

/// Opens `path` read-only (`O_RDONLY | O_CLOEXEC`), rejecting embedded NUL bytes with `EINVAL`
/// (`cli_program.tl` `os::open(path)`).
pub fn open(path: &[u8]) -> (r: Result<Fd, OsError>) with World + Alloc
    ensures match r {
        Result::Ok(_) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    open_with(path, OpenFlags::read_only(), 0u32)
}

/// Opens `path` with explicit `flags` and creation `mode`, rejecting embedded NUL bytes with `EINVAL`.
pub fn open_with(path: &[u8], flags: OpenFlags, mode: u32) -> (r: Result<Fd, OsError>) with World + Alloc
    ensures match r {
        Result::Ok(_) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    let cpath = make_c_path(path)?;
    let raw_fd = sys_openat(AT_FDCWD, cpath.as_ptr(), flags.bits, mode);
    if raw_fd >= 0i32 {
        Result::Ok(Fd::from_raw(raw_fd))
    } else {
        Result::Err(decode_neg_i32_err(raw_fd))
    }
}

/// Closes open descriptor `fd` (`cli_program.tl` `os::close(fd)`).
pub fn close(fd: Fd) -> (r: Result<(), OsError>) with World
    ensures match r {
        Result::Ok(()) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    io_close(fd)
}

/// Queries decoded `Metadata` for open descriptor `fd` via `sys_fstat`.
pub fn fstat(fd: Fd) -> (r: Result<Metadata, OsError>) with World
    ensures match r {
        Result::Ok(_) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    let mut raw = RawStat::default();
    let rc = sys_fstat(fd.as_raw(), &mut raw);
    if rc < 0i32 {
        return Result::Err(decode_neg_i32_err(rc));
    }
    let mode = decode_raw_stat_mode(&raw.raw);
    let size = read_u64_le(&raw.raw, 48usize);
    let mtime_sec = read_u64_le(&raw.raw, 88usize).cast_signed();
    let mtime_nsec = read_u64_le(&raw.raw, 96usize).cast_signed();
    Result::Ok(Metadata {
        size,
        mode,
        is_file: (mode & S_IFMT) == S_IFREG,
        is_dir: (mode & S_IFMT) == S_IFDIR,
        mtime_sec,
        mtime_nsec,
    })
}

/// Reads the entire contents of the file at `path` into an owned byte vector `Vec<u8>`.
pub fn read(path: &str) -> (r: Result<Vec<u8>, OsError>) with World + Alloc + div
    ensures match r {
        Result::Ok(_) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    // Closed by hand: the C back end calls no destructor, so dropping a `File` keeps its descriptor.
    let fd = open(path.as_bytes())?;
    let out = read_to_end(fd);
    let _ = close(fd);
    out
}

/// Reads `fd` to the end.
fn read_to_end(fd: Fd) -> (r: Result<Vec<u8>, OsError>) with World + Alloc + div
    ensures match r {
        Result::Ok(_) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    let max_len: usize = isize::MAX.cast_unsigned();
    let mut out = Vec::<u8>::new();
    let mut chunk: [u8; 4096] = splat::<u8, 4096>(0u8);
    loop {
        let step: Result<usize, OsError> = chunk.update_slice(|buf| io_read(fd, buf));
        match step {
            Result::Ok(0usize) => break,
            Result::Ok(n) => {
                if n > (max_len - out.len()) {
                    return Result::Err(OsError::from_errno(ENOMEM));
                }
                out.extend_from_slice(chunk.as_slice().sub_slice(0usize, n));
            }
            Result::Err(e) => {
                if e.is_interrupted() {
                    continue;
                }
                return Result::Err(e);
            }
        }
    }
    Result::Ok(out)
}

/// Reads the entire contents of the file at `path` and validates it as UTF-8 `String`.
///
/// Invalid UTF-8 bytes are reported as `OsError::from_errno(EINVAL)`.
pub fn read_to_string(path: &str) -> (r: Result<String, OsError>) with World + Alloc + div
    ensures match r {
        Result::Ok(_) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    let bytes = read(path)?;
    match String::from_utf8(bytes) {
        Result::Ok(s) => Result::Ok(s),
        Result::Err(_) => Result::Err(OsError::from_errno(EINVAL)),
    }
}

/// Creates or truncates `path` and writes every byte of `data` to it.
pub fn write(path: &str, data: &[u8]) -> (r: Result<(), OsError>) with World + Alloc + div
    requires (data.len() as Int) <= (i64::MAX as Int)
    ensures match r {
        Result::Ok(()) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    let fd = open_with(path.as_bytes(), OpenFlags::create_trunc(), DEFAULT_FILE_MODE)?;
    let wrote = write_all(fd, data);
    let _ = close(fd);
    wrote
}

/// Atomically replaces `path` with `data` by writing a sibling temporary file in the same directory
/// and renaming it into place.
///
/// Readers opening `path` concurrently observe either the previous file contents or the complete
/// `data`, never a half-written prefix; on error, the temporary file is removed on best effort.
pub fn write_atomic(path: &str, data: &[u8]) -> (r: Result<(), OsError>) with World + Alloc + div
    requires (data.len() as Int) <= (i64::MAX as Int)
    ensures match r {
        Result::Ok(()) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    let mut nonce: [u8; 8] = splat::<u8, 8>(0u8);
    let mut attempt: usize = 0usize;
    let mut tmp_path = String::new();
    let mut tmp_fd_opt: Option<Fd> = Option::None;
    while attempt < 16usize
        invariant attempt <= 16usize
        decreases 16usize - attempt
    {
        let _ = nonce.update_slice(|buf| fill_random(buf));
        nonce[0usize] = nonce[0usize] ^ u8::truncate(attempt);
        let cand = make_atomic_tmp_path(path, &nonce)?;
        match open_with(cand.as_bytes(), OpenFlags::create_new(), DEFAULT_FILE_MODE) {
            Result::Ok(fd) => {
                tmp_path = cand;
                tmp_fd_opt = Option::Some(fd);
                break;
            }
            Result::Err(e) => {
                if e.raw_errno() == EEXIST {
                    attempt += 1usize;
                    continue;
                }
                return Result::Err(e);
            }
        }
    }
    let Option::Some(tmp_fd) = tmp_fd_opt else {
        return Result::Err(OsError::from_errno(EEXIST));
    };
    if let Result::Err(e) = write_all(tmp_fd, data) {
        let _ = close(tmp_fd);
        let _ = remove_file(tmp_path.as_str());
        return Result::Err(e);
    }
    let _ = close(tmp_fd);
    match rename(tmp_path.as_str(), path) {
        Result::Ok(()) => Result::Ok(()),
        Result::Err(e) => {
            let _ = remove_file(tmp_path.as_str());
            Result::Err(e)
        }
    }
}

/// Checks whether a filesystem entry currently exists at `path` (`r#exists` because `exists` is a
/// strict keyword, callable as `fs::exists(path)`).
pub fn r#exists(path: &str) -> (ok: bool) with World + Alloc
    ensures ok || !ok
{
    match open(path.as_bytes()) {
        Result::Ok(fd) => {
            let _ = close(fd);
            true
        }
        Result::Err(_) => false,
    }
}

/// Creates directory `path` and all missing parent directories with `DEFAULT_DIR_MODE`.
pub fn create_dir_all(path: &str) -> (r: Result<(), OsError>) with World + Alloc
    ensures match r {
        Result::Ok(()) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    let bs = path.as_bytes();
    if bs.len() == 0usize {
        return Result::Ok(());
    }
    let _ = make_c_path(bs)?;
    let mut i: usize = 0usize;
    while i < bs.len()
        invariant i <= bs.len()
        decreases bs.len() - i
    {
        let ghost i0 = i;
        while i < bs.len() && bs[i] == b'/'
            invariant i0 <= i && i <= bs.len()
            decreases bs.len() - i
        {
            i += 1usize;
        }
        if i >= bs.len() {
            break;
        }
        i += 1usize;
        while i < bs.len() && bs[i] != b'/'
            invariant i0 < i && i <= bs.len()
            decreases bs.len() - i
        {
            i += 1usize;
        }
        let prefix = bs.sub_slice(0usize, i);
        let cprefix = make_c_path(prefix)?;
        let rc = ffi_mkdirat(AT_FDCWD, cprefix.as_ptr(), DEFAULT_DIR_MODE);
        if rc == 0i32 {
            continue;
        }
        if rc == -EEXIST {
            match open(prefix) {
                Result::Ok(fd) => {
                    let meta_r = fstat(fd);
                    let _ = close(fd);
                    match meta_r {
                        Result::Ok(meta) => {
                            if !meta.is_dir {
                                return Result::Err(OsError::from_errno(EEXIST));
                            }
                        }
                        Result::Err(e) => return Result::Err(e),
                    }
                }
                Result::Err(e) => return Result::Err(e),
            }
        } else {
            return Result::Err(decode_neg_i32_err(rc));
        }
    }
    Result::Ok(())
}

/// Removes the file at `path`.
pub fn remove_file(path: &str) -> (r: Result<(), OsError>) with World + Alloc
    ensures match r {
        Result::Ok(()) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    let cpath = make_c_path(path.as_bytes())?;
    let rc = ffi_unlinkat(AT_FDCWD, cpath.as_ptr(), 0u32);
    if rc == 0i32 {
        Result::Ok(())
    } else {
        Result::Err(decode_neg_i32_err(rc))
    }
}

/// Atomically renames `from` to `to` within the same filesystem.
pub fn rename(from: &str, to: &str) -> (r: Result<(), OsError>) with World + Alloc
    ensures match r {
        Result::Ok(()) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    let cfrom = make_c_path(from.as_bytes())?;
    let cto = make_c_path(to.as_bytes())?;
    let rc = ffi_renameat(AT_FDCWD, cfrom.as_ptr(), AT_FDCWD, cto.as_ptr());
    if rc == 0i32 {
        Result::Ok(())
    } else {
        Result::Err(decode_neg_i32_err(rc))
    }
}

/// Lists all entries in directory `path` as `(entry_name, is_dir)` pairs excluding `.` and `..`,
/// sorted deterministically in ascending lexicographic order by `entry_name`.
pub fn read_dir_entries(path: &str) -> (r: Result<Vec<(String, bool)>, OsError>) with World + Alloc
    ensures match r {
        Result::Ok(_) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    let cpath = make_c_path(path.as_bytes())?;
    let mut cap: usize = 4096usize;
    for _attempt in 0usize..13usize {
        let mut buf = Vec::<u8>::filled(cap, 0u8);
        let n = buf.update_slice(|slice| ffi_rt_readdir(cpath.as_ptr(), slice));
        if n >= 0isize {
            let total = usize::narrow(n);
            let mut entries = Vec::<(String, bool)>::new();
            let mut pos: usize = 0usize;
            while pos < total
                decreases total - pos
            {
                let tag = buf[pos];
                let is_dir = tag == b'D';
                pos += 1usize;
                let name_start = pos;
                while pos < total && buf[pos] != 0u8
                    decreases total - pos
                {
                    pos += 1usize;
                }
                let name_end = pos;
                if pos < total && buf[pos] == 0u8 {
                    pos += 1usize;
                }
                if name_end > name_start {
                    let name_slice = buf.as_slice().sub_slice(name_start, name_end);
                    let mut name_bytes = Vec::<u8>::with_capacity(name_end - name_start);
                    name_bytes.extend_from_slice(name_slice);
                    let name = match String::from_utf8(name_bytes) {
                        Result::Ok(s) => s,
                        Result::Err(_) => return Result::Err(OsError::from_errno(EINVAL)),
                    };
                    if name.as_str() != "." && name.as_str() != ".." {
                        entries.push((name, is_dir));
                    }
                }
            }
            sort_dir_entries(&mut entries);
            return Result::Ok(entries);
        }
        if n == ERANGE_NEG && cap <= 8_388_608usize {
            cap = cap * 2usize;
        } else {
            return Result::Err(decode_neg_isize_err(n));
        }
    }
    Result::Err(OsError::from_errno(EIO))
}

// ---- Ghost syscall refinement specifications & laws -------------------------------------------------

/// Precondition of `sys_openat` at the `SyscallArgs` boundary.
pub open(pub) ghost fn sys_openat_req(args: SyscallArgs, pre: MemView) -> Prop {
    pre(args.a1).is_some()
}

/// Postcondition of `sys_openat` at the `SyscallArgs` boundary.
pub open(pub) ghost fn sys_openat_ens(
    _args: SyscallArgs,
    pre: MemView,
    ret: u64,
    post: MemView,
    _live: Seq<MemRange>,
    _img: Seq<MemRange>,
    _stk: MemRange,
) -> Prop {
    (is_syscall_err(ret) || (ret as Int) <= (i32::MAX as Int))
        && mem_unchanged_outside(pre, post, 0u64, 0)
}

/// Precondition of legacy `sys_open` at the `SyscallArgs` boundary.
pub open(pub) ghost fn sys_open_req(args: SyscallArgs, pre: MemView) -> Prop {
    pre(args.a0).is_some()
}

/// Postcondition of legacy `sys_open` at the `SyscallArgs` boundary.
pub open(pub) ghost fn sys_open_ens(
    _args: SyscallArgs,
    pre: MemView,
    ret: u64,
    post: MemView,
    _live: Seq<MemRange>,
    _img: Seq<MemRange>,
    _stk: MemRange,
) -> Prop {
    (is_syscall_err(ret) || (ret as Int) <= (i32::MAX as Int))
        && mem_unchanged_outside(pre, post, 0u64, 0)
}

/// Precondition of `sys_fstat` at the `SyscallArgs` boundary.
pub open(pub) ghost fn sys_fstat_req(args: SyscallArgs, pre: MemView) -> Prop {
    read_mem_slice(pre, args.a1, 144).is_some()
}

/// Postcondition of `sys_fstat` at the `SyscallArgs` boundary.
pub open(pub) ghost fn sys_fstat_ens(
    args: SyscallArgs,
    pre: MemView,
    ret: u64,
    post: MemView,
    _live: Seq<MemRange>,
    _img: Seq<MemRange>,
    _stk: MemRange,
) -> Prop {
    fixed_buf_ens(pre, post, ret, args.a1, 144)
}

/// `sys_openat` refines `tcb::spec::abi::syscall::pinned_syscall(SyscallKey::Openat)`.
pub law sys_openat_weakens_pinned()
    ensures weakens_syscall(SyscallKey::Openat, sys_openat_req, sys_openat_ens)
    by crush([weakens_syscall, pinned_syscall, sys_openat_req, sys_openat_ens]);

/// `sys_open` refines `tcb::spec::abi::syscall::pinned_syscall(SyscallKey::Open)`.
pub law sys_open_weakens_pinned()
    ensures weakens_syscall(SyscallKey::Open, sys_open_req, sys_open_ens)
    by crush([weakens_syscall, pinned_syscall, sys_open_req, sys_open_ens]);

/// `sys_fstat` refines `tcb::spec::abi::syscall::pinned_syscall(SyscallKey::Fstat)`.
pub law sys_fstat_weakens_pinned()
    ensures weakens_syscall(SyscallKey::Fstat, sys_fstat_req, sys_fstat_ens)
    by crush([weakens_syscall, pinned_syscall, sys_fstat_req, sys_fstat_ens]);

/// `RawStat` has exact byte size `144`, matching `tcb/spec/abi/syscall.tl`'s `Fstat` buffer size.
#[simp]
pub law raw_stat_size_matches_tcb()
    ensures size_of::<RawStat>() == RAW_STAT_BYTES
    by crush([size_of::ensures, RAW_STAT_BYTES]);
