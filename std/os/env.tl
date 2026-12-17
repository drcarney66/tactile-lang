//! Process command-line arguments, environment variables, and working directory (`std/os/env.tl`).
//!
//! Reads the immutable initial `argv`/`envp` vector recorded by `std::os::rt::_start` from the
//! System V / dyld startup state (`cli_program.tl`). All trait impls are
//! written by hand without `#[derive]`.

use crate::alloc::alloc::Alloc;
use crate::alloc::string::String;
use crate::alloc::vec::Vec;
use crate::clone::Clone;
use crate::cmp::View;
use crate::fmt::{Debug, Display, FmtError, Write};
use crate::mem::size_of;
use crate::os::io::{EIO, EINVAL, OsError};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::ghost_num::{Int, Nat};
use lang::int::{i64, isize, u8, usize};
use lang::iter::Iterator;
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use lang::world::World;
use tactics_api::attrs::simp;

// ---- `VarError` -------------------------------------------------------------------------------------

/// Error returned when querying an environment variable as UTF-8.
pub enum VarError {
    /// No environment variable with the requested key exists.
    NotPresent,
    /// The variable exists, but its raw bytes are not valid UTF-8.
    NotUnicode,
}

impl Copy for VarError {
    open(pub) fn copy(&self) -> (r: VarError)
        ensures r == *self
    {
        match self {
            VarError::NotPresent => VarError::NotPresent,
            VarError::NotUnicode => VarError::NotUnicode,
        }
    }
}

impl Clone for VarError {
    open(pub) fn clone(&self) -> (c: VarError)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for VarError {
    open(pub) fn eq(&self, other: &VarError) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (VarError::NotPresent, VarError::NotPresent)
            | (VarError::NotUnicode, VarError::NotUnicode) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([VarError::eq]);
}

impl Display for VarError {
    open(pub) ghost fn display_text(&self) -> Seq<u8> {
        match self {
            VarError::NotPresent => "environment variable not found".view(),
            VarError::NotUnicode => "environment variable is not valid utf-8".view(),
        }
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        match self {
            VarError::NotPresent => f.write_str("environment variable not found"),
            VarError::NotUnicode => f.write_str("environment variable is not valid utf-8"),
        }
    }
}

impl Debug for VarError {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> {
        match self {
            VarError::NotPresent => "VarError::NotPresent".view(),
            VarError::NotUnicode => "VarError::NotUnicode".view(),
        }
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        match self {
            VarError::NotPresent => f.write_str("VarError::NotPresent"),
            VarError::NotUnicode => f.write_str("VarError::NotUnicode"),
        }
    }
}

// ---- Runtime startup-table and path FFI bindings (`__tl_rt_*`) --------------------------------------

/// POSIX `ERANGE` (`34`): buffer too small for `getcwd` / `readlink`.
const ERANGE_NEG: isize = -34isize;

/// Ghost answer witness for `ffi_rt_argv`.
ghost fn ffi_rt_argv_answer() -> (entries: &[&[u8]]) from 'static
    ensures (entries.len() as Int) * (size_of::<String>() as Int) <= (isize::MAX as Int)
{
    &[]
}

/// Returns the immutable startup `argv[0..argc]` slice captured by `std::os::rt::_start`.
#[ffi("__tl_rt_argv", satisfied_by = ffi_rt_argv_answer)]
fn ffi_rt_argv() -> (entries: &[&[u8]]) from 'static with World
    ensures (entries.len() as Int) * (size_of::<String>() as Int) <= (isize::MAX as Int);

/// Ghost answer witness for `ffi_rt_envp`.
ghost fn ffi_rt_envp_answer() -> (entries: &[(&[u8], &[u8])]) from 'static
    ensures (entries.len() as Int) <= (isize::MAX as Int)
{
    &[]
}

/// Returns the immutable startup `(key, value)` environment slice captured by `std::os::rt::_start`.
#[ffi("__tl_rt_envp", satisfied_by = ffi_rt_envp_answer)]
fn ffi_rt_envp() -> (entries: &[(&[u8], &[u8])]) from 'static with World
    ensures (entries.len() as Int) <= (isize::MAX as Int);

/// Ghost answer witness for `ffi_rt_getcwd`.
ghost fn ffi_rt_getcwd_answer(buf: &mut [u8]) -> (n: isize)
    requires (buf.len() as Int) <= (i64::MAX as Int)
    ensures (n as Int) <= (buf.len() as Int)
{
    0isize
}

/// Writes the current working directory into `buf`, returning byte length or `-errno`.
#[ffi("__tl_rt_getcwd", satisfied_by = ffi_rt_getcwd_answer)]
fn ffi_rt_getcwd(buf: &mut [u8]) -> (n: isize) with World
    requires (buf.len() as Int) <= (i64::MAX as Int)
    ensures (n as Int) <= (buf.len() as Int);

/// Ghost answer witness for `ffi_rt_current_exe`.
ghost fn ffi_rt_current_exe_answer(buf: &mut [u8]) -> (n: isize)
    requires (buf.len() as Int) <= (i64::MAX as Int)
    ensures (n as Int) <= (buf.len() as Int)
{
    0isize
}

/// Writes the current executable path into `buf`, returning byte length or `-errno`.
#[ffi("__tl_rt_current_exe", satisfied_by = ffi_rt_current_exe_answer)]
fn ffi_rt_current_exe(buf: &mut [u8]) -> (n: isize) with World
    requires (buf.len() as Int) <= (i64::MAX as Int)
    ensures (n as Int) <= (buf.len() as Int);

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

// ---- `ArgsOs` and `Args` iterators ------------------------------------------------------------------

/// Pure iterator over raw OS command-line argument byte slices (`&[u8]`), backing
/// `os::args().collect()` (`cli_program.tl`).
pub struct ArgsOs {
    entries: &[&[u8]],
    pos: usize,
    total: usize,
    ghost items: Seq<&[u8]>,
} invariant {
    self.pos <= self.total
        && self.total == self.entries.len()
        && (self.total as Nat) == self.items.len()
        && forall i in 0usize..self.total { self.entries[i] == self.items.index_at(i as Nat) }
}

impl ArgsOs {
    /// Number of remaining unyielded command-line arguments.
    pub open fn len(&self) -> (n: usize)
        ensures (n as Nat) == self.remaining().len()
    {
        self.total - self.pos
    }

    /// Whether no unyielded command-line arguments remain.
    pub open(pub) fn is_empty(&self) -> (empty: bool)
        ensures empty <==> (self.len() == 0usize)
    {
        self.len() == 0usize
    }
}

impl Iterator for ArgsOs {
    type Item = &[u8];

    ghost fn seen(&self) -> Seq<&[u8]> {
        self.items.subrange(0, self.pos as Nat)
    }

    ghost fn remaining(&self) -> Seq<&[u8]> {
        self.items.subrange(self.pos as Nat, self.total as Nat)
    }

    fn next(&mut self) -> (r: Option<&[u8]>)
        ensures match r {
            Option::Some(arg) => old(self).remaining().len() > 0
                && arg == old(self).remaining().index_at(0)
                && self.seen() == old(self).seen().push(arg)
                && self.remaining() == old(self).remaining().subrange(1, old(self).remaining().len()),
            Option::None => old(self).remaining().len() == 0
                && self.seen() == old(self).seen()
                && self.remaining() == Seq::empty(),
        }
    {
        if self.pos < self.total {
            let arg = self.entries[self.pos];
            self.pos += 1usize;
            Option::Some(arg)
        } else {
            Option::None
        }
    }
}

/// Iterator over environment `(key, value)` byte-slice pairs captured from the process environment.
pub struct VarsOs {
    entries: &[(&[u8], &[u8])],
    pos: usize,
    total: usize,
    ghost items: Seq<(&[u8], &[u8])>,
} invariant {
    self.pos <= self.total
        && self.total == self.entries.len()
        && (self.total as Nat) == self.items.len()
        && forall i in 0usize..self.total { self.entries[i] == self.items.index_at(i as Nat) }
}

impl VarsOs {
    /// Number of remaining environment entries.
    pub open fn len(&self) -> (n: usize)
        ensures (n as Nat) == self.remaining().len()
    {
        self.total - self.pos
    }

    /// Whether all environment entries have been yielded.
    pub open(pub) fn is_empty(&self) -> (empty: bool)
        ensures empty <==> (self.len() == 0usize)
    {
        self.len() == 0usize
    }
}

impl Iterator for VarsOs {
    type Item = (&[u8], &[u8]);

    ghost fn seen(&self) -> Seq<(&[u8], &[u8])> {
        self.items.subrange(0, self.pos as Nat)
    }

    ghost fn remaining(&self) -> Seq<(&[u8], &[u8])> {
        self.items.subrange(self.pos as Nat, self.total as Nat)
    }

    fn next(&mut self) -> (r: Option<(&[u8], &[u8])>)
        ensures match r {
            Option::Some(pair) => old(self).remaining().len() > 0
                && pair == old(self).remaining().index_at(0)
                && self.seen() == old(self).seen().push(pair)
                && self.remaining() == old(self).remaining().subrange(1, old(self).remaining().len()),
            Option::None => old(self).remaining().len() == 0
                && self.seen() == old(self).seen()
                && self.remaining() == Seq::empty(),
        }
    {
        if self.pos < self.total {
            let pair = self.entries[self.pos];
            self.pos += 1usize;
            Option::Some(pair)
        } else {
            Option::None
        }
    }
}

// ---- Process argument & environment queries ---------------------------------------------------------

/// Returns an iterator over the raw byte-slice command-line arguments (`argv[0..argc]`) captured at
/// process entry (`cli_program.tl`: `let args: Vec<&[u8]> = os::args().collect();`).
pub fn args() -> (it: ArgsOs) with World
    ensures it.seen() == Seq::empty()
{
    let entries = ffi_rt_argv();
    let total = entries.len();
    ArgsOs {
        entries,
        pos: 0usize,
        total,
        ghost items: entries.view(),
    }
}

/// Returns the number of command-line arguments (`argc`) passed to the process.
pub fn argc() -> (n: usize) with World
    ensures n <= usize::MAX
{
    args().len()
}

/// Collects all command-line arguments as validated UTF-8 `String` values.
///
/// Returns `Result::Err(VarError::NotUnicode)` if any argument contains invalid UTF-8 bytes.
pub fn args_str() -> (r: Result<Vec<String>, VarError>) with World + Alloc
    ensures match r {
        Result::Ok(_) => true,
        Result::Err(e) => e == VarError::NotUnicode,
    }
{
    let mut it = args();
    let n = it.len();
    let max_bytes: usize = isize::MAX.cast_unsigned();
    let mut out = Vec::<String>::new();
    for i in 0usize..n
        invariant it.len() == (n - i) && out.len() <= i
        invariant (n as Int) * (size_of::<String>() as Int) <= (isize::MAX as Int)
    {
        match it.next() {
            Option::None => break,
            Option::Some(raw) => {
                if raw.len() > max_bytes {
                    return Result::Err(VarError::NotUnicode);
                }
                let mut bytes = Vec::<u8>::with_capacity(raw.len());
                bytes.extend_from_slice(raw);
                match String::from_utf8(bytes) {
                    Result::Ok(s) => out.push(s),
                    Result::Err(_) => return Result::Err(VarError::NotUnicode),
                }
            }
        }
    }
    Result::Ok(out)
}

/// Looks up environment variable `key` as raw bytes, returning `Option::None` if unset.
pub fn var_bytes(key: &[u8]) -> (r: Option<Vec<u8>>) with World + Alloc
    ensures match r {
        Option::Some(_) | Option::None => true,
    }
{
    let mut it = vars_os();
    let n = it.len();
    let max_bytes: usize = isize::MAX.cast_unsigned();
    for i in 0usize..n
        invariant it.len() == (n - i)
    {
        match it.next() {
            Option::None => break,
            Option::Some((k, v)) => {
                if k == key {
                    if v.len() > max_bytes {
                        return Option::None;
                    }
                    let mut out = Vec::<u8>::with_capacity(v.len());
                    out.extend_from_slice(v);
                    return Option::Some(out);
                }
            }
        }
    }
    Option::None
}

/// Looks up environment variable `key` as a validated UTF-8 `String`.
pub fn var(key: &str) -> (r: Result<String, VarError>) with World + Alloc
    ensures match r {
        Result::Ok(_) | Result::Err(_) => true,
    }
{
    match var_bytes(key.as_bytes()) {
        Option::None => Result::Err(VarError::NotPresent),
        Option::Some(bytes) => match String::from_utf8(bytes) {
            Result::Ok(s) => Result::Ok(s),
            Result::Err(_) => Result::Err(VarError::NotUnicode),
        },
    }
}

/// Returns an iterator over all raw `(key, value)` environment pairs captured at startup.
pub fn vars_os() -> (it: VarsOs) with World
    ensures it.seen() == Seq::empty()
{
    let entries = ffi_rt_envp();
    let total = entries.len();
    VarsOs {
        entries,
        pos: 0usize,
        total,
        ghost items: entries.view(),
    }
}

/// Returns the current working directory of the process as a UTF-8 `String`.
pub fn current_dir() -> (r: Result<String, OsError>) with World + Alloc
    ensures match r {
        Result::Ok(_) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    let mut cap: usize = 4096usize;
    for _attempt in 0usize..5usize
        invariant cap >= 4096usize && cap <= 65536usize
    {
        let mut buf = Vec::<u8>::filled(cap, 0u8);
        let n = buf.update_slice(|slice| ffi_rt_getcwd(slice));
        if n >= 0isize {
            let len = usize::narrow(n);
            buf.truncate(len);
            return match String::from_utf8(buf) {
                Result::Ok(s) => Result::Ok(s),
                Result::Err(_) => Result::Err(OsError::from_errno(EINVAL)),
            };
        }
        if n == ERANGE_NEG && cap <= 32768usize {
            cap = cap * 2usize;
        } else {
            return Result::Err(decode_neg_isize_err(n));
        }
    }
    Result::Err(OsError::from_errno(EIO))
}

/// Returns the path of the currently running executable image.
pub fn current_exe() -> (r: Result<String, OsError>) with World + Alloc
    ensures match r {
        Result::Ok(_) => true,
        Result::Err(e) => e.raw_errno() > 0i32,
    }
{
    let mut cap: usize = 4096usize;
    for _attempt in 0usize..5usize
        invariant cap >= 4096usize && cap <= 65536usize
    {
        let mut buf = Vec::<u8>::filled(cap, 0u8);
        let n = buf.update_slice(|slice| ffi_rt_current_exe(slice));
        if n >= 0isize {
            let len = usize::narrow(n);
            buf.truncate(len);
            return match String::from_utf8(buf) {
                Result::Ok(s) => Result::Ok(s),
                Result::Err(_) => Result::Err(OsError::from_errno(EINVAL)),
            };
        }
        if n == ERANGE_NEG && cap <= 32768usize {
            cap = cap * 2usize;
        } else {
            return Result::Err(decode_neg_isize_err(n));
        }
    }
    Result::Err(OsError::from_errno(EIO))
}

// ---- Ghost environment lookup specification & laws --------------------------------------------------

/// Pure ghost specification of first-match lookup in an ordered `(key, value)` environment table.
pub open(pub) ghost fn env_lookup(pairs: Seq<(Seq<u8>, Seq<u8>)>, key: Seq<u8>) -> Option<Seq<u8>>
    decreases pairs.len()
{
    if pairs.len() == 0 {
        Option::None
    } else if pairs.index_at(0).0 == key {
        Option::Some(pairs.index_at(0).1)
    } else {
        env_lookup(pairs.subrange(1, pairs.len()), key)
    }
}

/// Looking up any key in an empty environment table returns `Option::None`.
#[simp]
pub law env_lookup_empty(key: Seq<u8>)
    ensures env_lookup(Seq::empty(), key) == Option::None
    by simp([env_lookup, Seq::empty]);

/// Looking up the head key of a non-empty environment table returns its associated value immediately.
#[simp]
pub law env_lookup_cons_hit(key: Seq<u8>, val: Seq<u8>, rest: Seq<(Seq<u8>, Seq<u8>)>)
    ensures env_lookup(Seq::cons((key, val), rest), key) == Option::Some(val)
    by crush([env_lookup, Seq::cons]);

/// `ArgsOs::len()` equals the mathematical length of `it.remaining()`.
#[simp]
pub law args_os_len_matches_remaining(it: ArgsOs)
    ensures (it.len() as Nat) == it.remaining().len()
    by crush([ArgsOs::len]);
