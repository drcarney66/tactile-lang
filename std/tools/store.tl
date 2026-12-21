//! Content-addressed store client API covering all twelve Tactile object kinds (`std/tools/store.tl`).
//!
//! Pure userland Tactile API over `std::tools::blake3::Digest` and
//! `std::os::fs` (zero `#[ffi]` or `#[syscall]` declarations). Supports content-addressed
//! `put`/`get`/`has`/`closure`/`gc` and named root management across all 12 object kinds.
//! All trait impls are written by hand without `#[derive]`.

use crate::alloc::alloc::Alloc;
use crate::alloc::hashmap::HashMap;
use crate::alloc::string::String;
use crate::alloc::vec::Vec;
use crate::clone::Clone;
use crate::cmp::View;
use crate::fmt::{Debug, Display, FmtError, Write};
use crate::hash::{Hash, Hasher};
use crate::mem::{Drop, drop, size_of};
use crate::os::fs;
use crate::os::io::{ENOMEM, OsError, OsErrorKind};
use crate::tools::blake3::{
    Digest, Hasher as Blake3Hasher, blake3_spec, hash as blake3_hash, nat_to_u64_trunc,
};
use lang::array::splat;
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::ghost_num::Nat;
use lang::int::{isize, u8, u32, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use lang::world::World;
use tactics_api::attrs::simp;

// ---- Store format version & the twelve canonical Tactile object kinds ------------------------------------

/// Canonical on-disk store object envelope format version (`1`).
pub const STORE_FORMAT_VERSION: u32 = 1u32;

/// Closed set of the twelve content-addressed store object kinds.
pub enum ObjectKind {
    /// Source unit `.tl` bytes and item-comptime output (`tag = 1`).
    SourceUnit,
    /// Model or machine interface hash record (`tag = 2`).
    Interface,
    /// One recursive Core0 SCC keyed by implementation hash (`tag = 3`).
    CoreScc,
    /// One function in one dialect (`ir::FunArena<D>`, `FunHash`, `tag = 4`).
    FunArena,
    /// One checker witness for one function (`WitnessHash`, `tag = 5`).
    Witness,
    /// Exported kernel declaration (`DeclHash`, `tag = 6`).
    Declaration,
    /// Proof success keyed by statement hash with read set and fired rules (`tag = 7`).
    ProofSuccess,
    /// Proof failure keyed by `(statement, tactic_hash, budget)` (`tag = 8`).
    ProofFailure,
    /// Checked function certificate (`CertKey`, `tag = 9`).
    Certificate,
    /// Compiled object file with symbol table and relocations (`ObjHash`, `tag = 10`).
    ObjectFile,
    /// Linked executable or library image with its `ProgCert` (`ImageHash`, `tag = 11`).
    Image,
    /// Checker verification receipt keyed by `(unit_key, checker_identity)` (`tag = 12`).
    Receipt,
}

impl Copy for ObjectKind {
    open(pub) fn copy(&self) -> (r: ObjectKind)
        ensures r == *self
    {
        match self {
            ObjectKind::SourceUnit => ObjectKind::SourceUnit,
            ObjectKind::Interface => ObjectKind::Interface,
            ObjectKind::CoreScc => ObjectKind::CoreScc,
            ObjectKind::FunArena => ObjectKind::FunArena,
            ObjectKind::Witness => ObjectKind::Witness,
            ObjectKind::Declaration => ObjectKind::Declaration,
            ObjectKind::ProofSuccess => ObjectKind::ProofSuccess,
            ObjectKind::ProofFailure => ObjectKind::ProofFailure,
            ObjectKind::Certificate => ObjectKind::Certificate,
            ObjectKind::ObjectFile => ObjectKind::ObjectFile,
            ObjectKind::Image => ObjectKind::Image,
            ObjectKind::Receipt => ObjectKind::Receipt,
        }
    }
}

impl Clone for ObjectKind {
    open(pub) fn clone(&self) -> (c: ObjectKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for ObjectKind {
    open(pub) fn eq(&self, other: &ObjectKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.tag_byte() == other.tag_byte()
    }
    law eq_spec(a, b) by crush([ObjectKind::eq, ObjectKind::tag_byte]);
}

impl Ord for ObjectKind {
    open(pub) fn cmp(&self, other: &ObjectKind) -> (ord: Ordering)
        ensures ord == self.tag_byte().cmp(&other.tag_byte())
    {
        self.tag_byte().cmp(&other.tag_byte())
    }
    law cmp_eq(a, b) by crush([ObjectKind::cmp, ObjectKind::tag_byte]);
    law cmp_antisym(a, b) by crush([ObjectKind::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([ObjectKind::cmp]);
}

impl Hash for ObjectKind {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H {
        state.write_u8(self.tag_byte())
    }
}

impl Display for ObjectKind {
    open(pub) ghost fn display_text(&self) -> Seq<u8> {
        self.dir_name().view()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str(self.dir_name())
    }
}

impl ObjectKind {
    /// Canonical 1-byte domain-separation tag (`1..=12`) included in every object's BLAKE3 envelope.
    pub open(pub) fn tag_byte(&self) -> (tag: u8)
        ensures 1u8 <= tag && tag <= 12u8
    {
        match self {
            ObjectKind::SourceUnit => 1u8,
            ObjectKind::Interface => 2u8,
            ObjectKind::CoreScc => 3u8,
            ObjectKind::FunArena => 4u8,
            ObjectKind::Witness => 5u8,
            ObjectKind::Declaration => 6u8,
            ObjectKind::ProofSuccess => 7u8,
            ObjectKind::ProofFailure => 8u8,
            ObjectKind::Certificate => 9u8,
            ObjectKind::ObjectFile => 10u8,
            ObjectKind::Image => 11u8,
            ObjectKind::Receipt => 12u8,
        }
    }

    /// Decodes a canonical 1-byte tag (`1..=12`) back into its `ObjectKind`.
    pub open(pub) fn from_tag_byte(tag: u8) -> (r: Option<ObjectKind>)
        ensures match r {
            Option::Some(k) => k.tag_byte() == tag,
            Option::None => tag < 1u8 || tag > 12u8,
        }
    {
        match tag {
            1u8 => Option::Some(ObjectKind::SourceUnit),
            2u8 => Option::Some(ObjectKind::Interface),
            3u8 => Option::Some(ObjectKind::CoreScc),
            4u8 => Option::Some(ObjectKind::FunArena),
            5u8 => Option::Some(ObjectKind::Witness),
            6u8 => Option::Some(ObjectKind::Declaration),
            7u8 => Option::Some(ObjectKind::ProofSuccess),
            8u8 => Option::Some(ObjectKind::ProofFailure),
            9u8 => Option::Some(ObjectKind::Certificate),
            10u8 => Option::Some(ObjectKind::ObjectFile),
            11u8 => Option::Some(ObjectKind::Image),
            12u8 => Option::Some(ObjectKind::Receipt),
            _ => Option::None,
        }
    }

    /// Canonical store subdirectory name for this object kind.
    pub open(pub) fn dir_name(&self) -> (s: &str)
        ensures s.len() > 0usize
    {
        match self {
            ObjectKind::SourceUnit => "source",
            ObjectKind::Interface => "iface",
            ObjectKind::CoreScc => "core_scc",
            ObjectKind::FunArena => "fun_arena",
            ObjectKind::Witness => "witness",
            ObjectKind::Declaration => "decl",
            ObjectKind::ProofSuccess => "proof_ok",
            ObjectKind::ProofFailure => "proof_fail",
            ObjectKind::Certificate => "cert",
            ObjectKind::ObjectFile => "obj",
            ObjectKind::Image => "image",
            ObjectKind::Receipt => "receipt",
        }
    }
}

// ---- `ObjectKey`, `StoreObject`, `GcStats`, and `StoreError` ----------------------------------------

/// Typed content-addressed key `(kind, digest)` uniquely identifying one object in the store.
pub struct ObjectKey {
    /// Object kind tag.
    pub kind: ObjectKind,
    /// Canonical 32-byte BLAKE3 digest of the object's domain-separated envelope.
    pub digest: Digest,
}

impl Copy for ObjectKey {
    fn copy(&self) -> (r: ObjectKey)
        ensures r == *self
    {
        ObjectKey { kind: self.kind.copy(), digest: self.digest.copy() }
    }
}

impl Clone for ObjectKey {
    fn clone(&self) -> (c: ObjectKey)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for ObjectKey {
    open fn eq(&self, other: &ObjectKey) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.kind == other.kind && self.digest == other.digest
    }
    law eq_spec(a, b) by crush([ObjectKey::eq]);
}

impl Ord for ObjectKey {
    open fn cmp(&self, other: &ObjectKey) -> (ord: Ordering)
        ensures ord == self.kind.cmp(&other.kind).then(self.digest.cmp(&other.digest))
    {
        self.kind.cmp(&other.kind).then(self.digest.cmp(&other.digest))
    }
    law cmp_eq(a, b) by crush([ObjectKey::cmp]);
    law cmp_antisym(a, b) by crush([ObjectKey::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([ObjectKey::cmp]);
}

impl Hash for ObjectKey {
    fn hash<H: Hasher>(&self, state: H) -> H {
        self.digest.hash(self.kind.hash(state))
    }
}

/// Complete verified object retrieved from the content-addressed store.
pub struct StoreObject {
    /// Verified content-addressed key of this object.
    pub key: ObjectKey,
    /// Ordered list of direct dependency keys recorded in the envelope header.
    pub deps: Vec<ObjectKey>,
    /// Raw canonical payload bytes of this object.
    pub payload: Vec<u8>,
}

impl Drop for StoreObject {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let StoreObject { key: _, deps, payload } = self;
        let _ = (deps, payload);
    }
}

/// Summary statistics returned by mark-and-sweep garbage collection (`StoreClient::gc`).
pub struct GcStats {
    /// Number of reachable objects retained across all active GC roots.
    pub kept_objects: u64,
    /// Number of unreachable objects deleted from disk.
    pub removed_objects: u64,
    /// Total bytes reclaimed from deleted objects.
    pub freed_bytes: u64,
}

impl Copy for GcStats {
    open(pub) fn copy(&self) -> (r: GcStats)
        ensures r == *self
    {
        GcStats {
            kept_objects: self.kept_objects,
            removed_objects: self.removed_objects,
            freed_bytes: self.freed_bytes,
        }
    }
}

impl Clone for GcStats {
    open(pub) fn clone(&self) -> (c: GcStats)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for GcStats {
    open(pub) fn eq(&self, other: &GcStats) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.kept_objects == other.kept_objects
            && self.removed_objects == other.removed_objects
            && self.freed_bytes == other.freed_bytes
    }
    law eq_spec(a, b) by crush([GcStats::eq]);
}

/// Error returned by content-addressed store operations.
pub enum StoreError {
    /// Underlying OS filesystem error.
    Io(OsError),
    /// Requested object key was not found in the store.
    NotFound(ObjectKey),
    /// On-disk object payload failed BLAKE3 integrity verification on read.
    DigestMismatch {
        /// Key digest requested by the caller.
        expected: Digest,
        /// Actual digest recomputed from the on-disk envelope.
        actual: Digest,
    },
    /// Envelope header on disk was truncated or structurally malformed.
    CorruptHeader,
    /// Root name was empty or contained invalid path characters (`/` or `..`).
    InvalidRoot,
    /// Envelope version was not supported by this client (`!= STORE_FORMAT_VERSION`).
    UnsupportedVersion(u32),
}

impl Copy for StoreError {
    fn copy(&self) -> (r: StoreError)
        ensures r == *self
    {
        match self {
            StoreError::Io(e) => StoreError::Io(e.copy()),
            StoreError::NotFound(k) => StoreError::NotFound(k.copy()),
            StoreError::DigestMismatch { expected, actual } => StoreError::DigestMismatch {
                expected: expected.copy(),
                actual: actual.copy(),
            },
            StoreError::CorruptHeader => StoreError::CorruptHeader,
            StoreError::InvalidRoot => StoreError::InvalidRoot,
            StoreError::UnsupportedVersion(v) => StoreError::UnsupportedVersion(*v),
        }
    }
}

impl Clone for StoreError {
    fn clone(&self) -> (c: StoreError)
        ensures c == *self
    {
        self.copy()
    }
}

impl Display for StoreError {
    open(pub) ghost fn display_text(&self) -> Seq<u8> {
        match self {
            StoreError::Io(e) => "store io error: ".view() ++ e.display_text(),
            StoreError::NotFound(_) => "store object not found".view(),
            StoreError::DigestMismatch { .. } => "store object digest mismatch".view(),
            StoreError::CorruptHeader => "corrupt store object header".view(),
            StoreError::InvalidRoot => "invalid store root name".view(),
            StoreError::UnsupportedVersion(v) => "unsupported store version ".view() ++ v.display_text(),
        }
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        match self {
            StoreError::Io(e) => {
                f.write_str("store io error: ")?;
                Display::fmt(e, f)
            }
            StoreError::NotFound(_) => f.write_str("store object not found"),
            StoreError::DigestMismatch { .. } => f.write_str("store object digest mismatch"),
            StoreError::CorruptHeader => f.write_str("corrupt store object header"),
            StoreError::InvalidRoot => f.write_str("invalid store root name"),
            StoreError::UnsupportedVersion(v) => {
                f.write_str("unsupported store version ")?;
                Display::fmt(v, f)
            }
        }
    }
}

// ---- Ghost canonical envelope encoding & digest specification ---------------------------------------

/// Encodes a 64-bit natural length as 8 little-endian bytes for domain-separated envelope hashing.
pub open(pub) ghost fn encode_u64_le_spec(n: Nat) -> Seq<u8> {
    let v = nat_to_u64_trunc(n, 0u32);
    Seq::from([
        u8::truncate(v),
        u8::truncate(v >> 8u32),
        u8::truncate(v >> 16u32),
        u8::truncate(v >> 24u32),
        u8::truncate(v >> 32u32),
        u8::truncate(v >> 40u32),
        u8::truncate(v >> 48u32),
        u8::truncate(v >> 56u32),
    ])
}

/// Encodes dependency keys `deps[idx..]` canonically as `(tag_byte, 32-byte digest)` records.
pub open(pub) ghost fn encode_deps_spec(deps: Seq<ObjectKey>, idx: Nat) -> Seq<u8>
    requires idx <= deps.len()
    decreases deps.len() - idx
{
    if idx == deps.len() {
        Seq::empty()
    } else {
        let k = deps.index_at(idx);
        Seq::singleton(k.kind.tag_byte()) ++ k.digest.view() ++ encode_deps_spec(deps, idx + 1)
    }
}

/// Complete canonical domain-separated byte encoding of a store object `(kind, deps, payload)`.
pub open(pub) ghost fn encode_object_envelope(
    kind: ObjectKind,
    deps: Seq<ObjectKey>,
    payload: Seq<u8>,
) -> Seq<u8> {
    "TLST".view()
        ++ encode_u64_le_spec(STORE_FORMAT_VERSION as Nat)
        ++ Seq::singleton(kind.tag_byte())
        ++ encode_u64_le_spec(deps.len())
        ++ encode_deps_spec(deps, 0)
        ++ encode_u64_le_spec(payload.len())
        ++ payload
}

/// Canonical BLAKE3 `Digest` of `(kind, deps, payload)` over `encode_object_envelope`.
pub open(pub) ghost fn object_digest_spec(
    kind: ObjectKind,
    deps: Seq<ObjectKey>,
    payload: Seq<u8>,
) -> Digest {
    blake3_spec(encode_object_envelope(kind, deps, payload))
}

/// Pure helper computing the content-addressed `ObjectKey` for `(kind, deps, payload)` without I/O.
pub fn compute_object_key(kind: ObjectKind, deps: &[ObjectKey], payload: &[u8]) -> (key: ObjectKey)
    ensures key.kind == kind && key.digest == object_digest_spec(kind, deps.view(), payload.view())
{
    let mut h = Blake3Hasher::new();
    h.update(b"TLST");
    h.update_u64_le(STORE_FORMAT_VERSION as u64);
    let kind_tag: [u8; 1] = [kind.tag_byte()];
    h.update(kind_tag.as_slice());
    h.update_u64_le(deps.len() as u64);
    for i in 0usize..deps.len() {
        let dep_tag: [u8; 1] = [deps[i].kind.tag_byte()];
        h.update(dep_tag.as_slice());
        h.update(deps[i].digest.as_bytes().as_slice());
    }
    h.update_u64_le(payload.len() as u64);
    h.update(payload);
    ObjectKey { kind, digest: h.finalize() }
}

// ---- Internal envelope, path, and root-index helpers ------------------------------------------------

/// Minimum byte size of a valid `TLST` object envelope (`4 + 8 + 1 + 8 + 8 = 29`).
const ENVELOPE_MIN_BYTES: usize = 29usize;

/// Byte size of one serialized dependency record (`1`-byte kind tag + `32`-byte digest).
const DEP_RECORD_BYTES: usize = 33usize;

/// Appends `v` as 8 little-endian bytes onto `dst`.
fn push_u64_le(dst: &mut Vec<u8>, v: u64) with Alloc {
    let bs: [u8; 8] = [
        u8::truncate(v),
        u8::truncate(v >> 8u32),
        u8::truncate(v >> 16u32),
        u8::truncate(v >> 24u32),
        u8::truncate(v >> 32u32),
        u8::truncate(v >> 40u32),
        u8::truncate(v >> 48u32),
        u8::truncate(v >> 56u32),
    ];
    dst.extend_from_slice(bs.as_slice());
}

/// Decodes a little-endian `u64` from `src[off..off + 8]`.
fn read_u64_le(src: &[u8], off: usize) -> u64
    requires off + 8usize <= src.len()
{
    let b0: u64 = src[off] as u64;
    let b1: u64 = (src[off + 1usize] as u64) << 8u32;
    let b2: u64 = (src[off + 2usize] as u64) << 16u32;
    let b3: u64 = (src[off + 3usize] as u64) << 24u32;
    let b4: u64 = (src[off + 4usize] as u64) << 32u32;
    let b5: u64 = (src[off + 5usize] as u64) << 40u32;
    let b6: u64 = (src[off + 6usize] as u64) << 48u32;
    let b7: u64 = (src[off + 7usize] as u64) << 56u32;
    ((((((b0 | b1) | b2) | b3) | b4) | b5) | b6) | b7
}

/// Decodes an `ObjectKind` from its canonical `dir_name()`.
fn kind_from_dir_name(name: &str) -> Option<ObjectKind> {
    if name == "source" {
        Option::Some(ObjectKind::SourceUnit)
    } else if name == "iface" {
        Option::Some(ObjectKind::Interface)
    } else if name == "core_scc" {
        Option::Some(ObjectKind::CoreScc)
    } else if name == "fun_arena" {
        Option::Some(ObjectKind::FunArena)
    } else if name == "witness" {
        Option::Some(ObjectKind::Witness)
    } else if name == "decl" {
        Option::Some(ObjectKind::Declaration)
    } else if name == "proof_ok" {
        Option::Some(ObjectKind::ProofSuccess)
    } else if name == "proof_fail" {
        Option::Some(ObjectKind::ProofFailure)
    } else if name == "cert" {
        Option::Some(ObjectKind::Certificate)
    } else if name == "obj" {
        Option::Some(ObjectKind::ObjectFile)
    } else if name == "image" {
        Option::Some(ObjectKind::Image)
    } else if name == "receipt" {
        Option::Some(ObjectKind::Receipt)
    } else {
        Option::None
    }
}

/// Validates a GC root name (non-empty, no path separators, no `..`, not `.` or `.index`).
fn is_valid_root_name(name: &str) -> bool {
    let bs = name.as_bytes();
    if bs.len() == 0usize || name == "." || name == ".." || name == ".index" {
        return false;
    }
    for i in 0usize..bs.len() {
        let b = bs[i];
        if b == b'/' || b == b'\\' || b == 0u8 || b == b'\n' || b == b'\r' {
            return false;
        }
        if b == b'.' && (i + 1usize) < bs.len() && bs[i + 1usize] == b'.' {
            return false;
        }
    }
    true
}

/// Formats `key` as a single canonical manifest/root line `<kind_dir> <hex64>\n`.
fn format_key_line(key: ObjectKey) -> String with Alloc {
    let kind_dir = key.kind.dir_name();
    let hex_buf = key.digest.to_hex_string();
    let mut s = String::with_capacity(kind_dir.len() + 66usize);
    s.push_str(kind_dir);
    s.push(' ');
    s.push_str(hex_buf.as_str());
    s.push('\n');
    s
}

/// Parses a single `<kind_dir> <hex64>` line (with optional trailing whitespace) into `ObjectKey`.
fn parse_key_line(line: &str) -> Option<ObjectKey> {
    let trimmed = line.trim_ascii();
    let Option::Some(sp) = trimmed.find_byte(b' ') else {
        return Option::None;
    };
    if !trimmed.is_char_boundary(sp) || !trimmed.is_char_boundary(sp + 1usize) {
        return Option::None;
    }
    let kind_str = trimmed.sub_slice(0usize, sp);
    let hex_str = trimmed.sub_slice(sp + 1usize, trimmed.len()).trim_ascii();
    let Option::Some(kind) = kind_from_dir_name(kind_str) else {
        return Option::None;
    };
    match Digest::from_hex(hex_str) {
        Result::Ok(digest) => Option::Some(ObjectKey { kind, digest }),
        Result::Err(_) => Option::None,
    }
}

/// Splits UTF-8 text into non-empty lines (stripping `\r` and `\n`) as owned `String`s.
fn split_nonempty_lines(text: &str) -> Vec<String> with Alloc {
    let bs = text.as_bytes();
    let mut out = Vec::<String>::new();
    let mut pos: usize = 0usize;
    while pos < bs.len()
        invariant pos <= bs.len()
        decreases bs.len() - pos
    {
        let start = pos;
        while pos < bs.len() && bs[pos] != b'\n'
            invariant start <= pos && pos <= bs.len()
            decreases bs.len() - pos
        {
            pos += 1usize;
        }
        let mut end = pos;
        if pos < bs.len() && bs[pos] == b'\n' {
            pos += 1usize;
        }
        if end > start && bs[end - 1usize] == b'\r' {
            end -= 1usize;
        }
        if end > start && text.is_char_boundary(start) && text.is_char_boundary(end) {
            let seg = text.sub_slice(start, end).trim_ascii();
            if !seg.is_empty() {
                out.push(String::from_str(seg));
            }
        }
    }
    out
}

/// Encodes `(kind, deps, payload)` into the canonical `TLST` byte envelope matching `encode_object_envelope`.
fn encode_envelope_bytes(
    kind: ObjectKind,
    deps: &[ObjectKey],
    payload: &[u8],
) -> (r: Result<Vec<u8>, StoreError>) with Alloc {
    let max_len: usize = isize::MAX.cast_unsigned();
    let Option::Some(deps_bytes) = deps.len().checked_mul(DEP_RECORD_BYTES) else {
        return Result::Err(StoreError::Io(OsError::from_errno(ENOMEM)));
    };
    let Option::Some(header_bytes) = ENVELOPE_MIN_BYTES.checked_add(deps_bytes) else {
        return Result::Err(StoreError::Io(OsError::from_errno(ENOMEM)));
    };
    let Option::Some(total_bytes) = header_bytes.checked_add(payload.len()) else {
        return Result::Err(StoreError::Io(OsError::from_errno(ENOMEM)));
    };
    if total_bytes > max_len {
        return Result::Err(StoreError::Io(OsError::from_errno(ENOMEM)));
    }
    let mut buf = Vec::<u8>::with_capacity(total_bytes);
    buf.extend_from_slice(b"TLST");
    push_u64_le(&mut buf, STORE_FORMAT_VERSION as u64);
    buf.push(kind.tag_byte());
    push_u64_le(&mut buf, deps.len() as u64);
    for i in 0usize..deps.len() {
        buf.push(deps[i].kind.tag_byte());
        buf.extend_from_slice(deps[i].digest.as_bytes().as_slice());
    }
    push_u64_le(&mut buf, payload.len() as u64);
    buf.extend_from_slice(payload);
    Result::Ok(buf)
}

// ---- `Store` capability effect & filesystem-backed `StoreClient` ------------------------------------

/// Capability effect abstracting content-addressed store operations for both production clients
/// and in-memory test/proof handlers.
pub effect Store {
    /// Checks whether object `key` is present in the store.
    fn has(key: ObjectKey) -> Result<bool, StoreError>;

    /// Reads and integrity-checks object `key`, returning `Option::None` if absent.
    fn get(key: ObjectKey) -> (r: Result<Option<StoreObject>, StoreError>)
        ensures match r {
            Result::Ok(Option::Some(obj)) => obj.key == key,
            _ => true,
        };

    /// Persists `(kind, deps, payload)` under its canonical BLAKE3 `ObjectKey` and returns the key.
    fn put(kind: ObjectKind, deps: &[ObjectKey], payload: &[u8]) -> (r: Result<ObjectKey, StoreError>)
        ensures match r {
            Result::Ok(k) => k.kind == kind
                && k.digest == object_digest_spec(kind, deps.view(), payload.view()),
            Result::Err(_) => true,
        };

    /// Binds GC root `name` atomically to `key`.
    fn set_root(name: &str, key: ObjectKey) -> Result<(), StoreError>;

    /// Looks up the current target `ObjectKey` of named GC root `name`.
    fn get_root(name: &str) -> Result<Option<ObjectKey>, StoreError>;
}

/// Filesystem-backed content-addressed store client rooted at `root_dir`.
pub struct StoreClient {
    root_dir: String,
}

impl View for StoreClient {
    ghost type V = Seq<u8>;

    ghost fn view(&self) -> Seq<u8> {
        self.root_dir.view()
    }
}

impl Drop for StoreClient {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let StoreClient { root_dir } = self;
        let _ = root_dir;
    }
}

impl StoreClient {
    /// Opens or initializes a content-addressed store directory at `root_dir`.
    pub fn open(root_dir: &str) -> (r: Result<StoreClient, StoreError>) with World + Alloc
        ensures match r {
            Result::Ok(c) => c.root_dir().view() == root_dir.view(),
            Result::Err(_) => true,
        }
    {
        if let Result::Err(e) = fs::create_dir_all(root_dir) {
            return Result::Err(StoreError::Io(e));
        }
        Result::Ok(StoreClient { root_dir: String::from_str(root_dir) })
    }

    /// Borrows the store root directory path.
    pub fn root_dir(&self) -> (s: &str)
        ensures s.view() == self.view()
    {
        self.root_dir.as_str()
    }

    /// Builds `<root>/<kind>/<hh>` shard directory path for `key`.
    fn object_shard_dir(&self, key: ObjectKey) -> String with Alloc {
        let hex_buf = key.digest.to_hex_string();
        let hex = hex_buf.as_str();
        let shard = hex.sub_slice(0usize, 2usize);
        let kind_dir = key.kind.dir_name();
        let mut p = String::with_capacity(self.root_dir.len() + kind_dir.len() + 4usize);
        p.push_str(self.root_dir.as_str());
        p.push('/');
        p.push_str(kind_dir);
        p.push('/');
        p.push_str(shard);
        p
    }

    /// Builds `<root>/roots` directory path.
    fn roots_dir(&self) -> String with Alloc {
        let mut p = String::with_capacity(self.root_dir.len() + 6usize);
        p.push_str(self.root_dir.as_str());
        p.push_str("/roots");
        p
    }

    /// Builds `<root>/roots/<name>` file path for validated root `name`.
    fn root_file_path(&self, name: &str) -> String with Alloc {
        let mut p = String::with_capacity(self.root_dir.len() + 7usize + name.len());
        p.push_str(self.root_dir.as_str());
        p.push_str("/roots/");
        p.push_str(name);
        p
    }

    /// Builds `<root>/roots/.index` manifest path tracking all persisted GC root names.
    fn roots_index_path(&self) -> String with Alloc {
        let mut p = String::with_capacity(self.root_dir.len() + 13usize);
        p.push_str(self.root_dir.as_str());
        p.push_str("/roots/.index");
        p
    }

    /// Builds `<root>/objects.index` manifest path tracking all persisted object keys for GC.
    fn objects_index_path(&self) -> String with Alloc {
        let mut p = String::with_capacity(self.root_dir.len() + 14usize);
        p.push_str(self.root_dir.as_str());
        p.push_str("/objects.index");
        p
    }

    /// Records `key` in `<root>/objects.index` if not already listed.
    fn record_object_in_index(&self, key: ObjectKey) -> Result<(), StoreError> with World + Alloc + div {
        let idx_path = self.objects_index_path();
        let line = format_key_line(key);
        let mut content = match fs::read_to_string(idx_path.as_str()) {
            Result::Ok(s) => s,
            Result::Err(e) => {
                if e.kind() == OsErrorKind::NotFound {
                    String::new()
                } else {
                    return Result::Err(StoreError::Io(e));
                }
            }
        };
        if content.as_str().contains_str(line.as_str()) {
            return Result::Ok(());
        }
        content.push_str(line.as_str());
        match fs::write_atomic(idx_path.as_str(), content.as_bytes()) {
            Result::Ok(()) => Result::Ok(()),
            Result::Err(e) => Result::Err(StoreError::Io(e)),
        }
    }

    /// Records root `name` in `<root>/roots/.index` if not already listed.
    fn record_root_in_index(&self, name: &str) -> Result<(), StoreError> with World + Alloc + div {
        let idx_path = self.roots_index_path();
        let existing = match fs::read_to_string(idx_path.as_str()) {
            Result::Ok(s) => s,
            Result::Err(e) => {
                if e.kind() == OsErrorKind::NotFound {
                    String::new()
                } else {
                    return Result::Err(StoreError::Io(e));
                }
            }
        };
        let names = split_nonempty_lines(existing.as_str());
        for i in 0usize..names.len() {
            if names[i].as_str() == name {
                return Result::Ok(());
            }
        }
        let mut updated = existing;
        updated.push_str(name);
        updated.push('\n');
        match fs::write_atomic(idx_path.as_str(), updated.as_bytes()) {
            Result::Ok(()) => Result::Ok(()),
            Result::Err(e) => Result::Err(StoreError::Io(e)),
        }
    }

    /// Computes the sharded on-disk path `<root>/<kind>/<hh>/<hex64>` for `key`.
    pub fn object_path(&self, key: ObjectKey) -> (p: String) with Alloc
        ensures p.view().len() > self.root_dir().view().len()
    {
        let hex_buf = key.digest.to_hex_string();
        let hex = hex_buf.as_str();
        let shard = hex.sub_slice(0usize, 2usize);
        let kind_dir = key.kind.dir_name();
        let mut p = String::with_capacity(
            self.root_dir.len() + 1usize + kind_dir.len() + 1usize + 2usize + 1usize + 64usize,
        );
        p.push_str(self.root_dir.as_str());
        p.push('/');
        p.push_str(kind_dir);
        p.push('/');
        p.push_str(shard);
        p.push('/');
        p.push_str(hex);
        p
    }

    /// Checks whether object `key` exists on disk in this store.
    pub fn has(&self, key: ObjectKey) -> (r: Result<bool, StoreError>) with World + Alloc
        ensures match r {
            Result::Ok(_) | Result::Err(_) => true,
        }
    {
        let p = self.object_path(key);
        Result::Ok(fs::exists(p.as_str()))
    }

    /// Reads object `key` from disk and verifies its BLAKE3 envelope digest before returning it.
    pub fn get(&self, key: ObjectKey) -> (r: Result<Option<StoreObject>, StoreError>) with World + Alloc + div
        ensures match r {
            Result::Ok(Option::Some(obj)) => obj.key == key,
            _ => true,
        }
    {
        let p = self.object_path(key);
        let raw = match fs::read(p.as_str()) {
            Result::Ok(bs) => bs,
            Result::Err(e) => {
                if e.kind() == OsErrorKind::NotFound {
                    return Result::Ok(Option::None);
                }
                return Result::Err(StoreError::Io(e));
            }
        };

        let actual = blake3_hash(raw.as_slice());
        if actual != key.digest {
            return Result::Err(StoreError::DigestMismatch { expected: key.digest, actual });
        }

        let bs = raw.as_slice();
        if bs.len() < ENVELOPE_MIN_BYTES {
            return Result::Err(StoreError::CorruptHeader);
        }
        if bs[0usize] != b'T' || bs[1usize] != b'L' || bs[2usize] != b'S' || bs[3usize] != b'T' {
            return Result::Err(StoreError::CorruptHeader);
        }

        let ver = read_u64_le(bs, 4usize);
        if ver != (STORE_FORMAT_VERSION as u64) {
            let v32 = if ver <= (u32::MAX as u64) { u32::narrow(ver) } else { u32::MAX };
            return Result::Err(StoreError::UnsupportedVersion(v32));
        }

        let Option::Some(decoded_kind) = ObjectKind::from_tag_byte(bs[12usize]) else {
            return Result::Err(StoreError::CorruptHeader);
        };
        if decoded_kind != key.kind {
            return Result::Err(StoreError::CorruptHeader);
        }

        let dep_count_u64 = read_u64_le(bs, 13usize);
        let dep_count: usize = dep_count_u64 as usize;
        let Option::Some(deps_bytes) = dep_count.checked_mul(DEP_RECORD_BYTES) else {
            return Result::Err(StoreError::CorruptHeader);
        };
        let Option::Some(payload_len_off) = 21usize.checked_add(deps_bytes) else {
            return Result::Err(StoreError::CorruptHeader);
        };
        let Option::Some(payload_off) = payload_len_off.checked_add(8usize) else {
            return Result::Err(StoreError::CorruptHeader);
        };
        if payload_off > bs.len() {
            return Result::Err(StoreError::CorruptHeader);
        }

        let payload_len_u64 = read_u64_le(bs, payload_len_off);
        let payload_len: usize = payload_len_u64 as usize;
        if payload_len != (bs.len() - payload_off) {
            return Result::Err(StoreError::CorruptHeader);
        }

        let max_len: usize = isize::MAX.cast_unsigned();
        match dep_count.checked_mul(size_of::<ObjectKey>()) {
            Option::Some(dep_mem) => {
                if dep_mem > max_len {
                    return Result::Err(StoreError::CorruptHeader);
                }
            }
            Option::None => return Result::Err(StoreError::CorruptHeader),
        }
        let mut deps = Vec::<ObjectKey>::with_capacity(dep_count);
        for i in 0usize..dep_count {
            let rec_off = 21usize + (i * DEP_RECORD_BYTES);
            let Option::Some(dkind) = ObjectKind::from_tag_byte(bs[rec_off]) else {
                return Result::Err(StoreError::CorruptHeader);
            };
            let mut dbytes: [u8; 32] = splat::<u8, 32>(0u8);
            for j in 0usize..32usize {
                dbytes[j] = bs[(rec_off + 1usize) + j];
            }
            deps.push(ObjectKey { kind: dkind, digest: Digest::from_bytes(dbytes) });
        }

        let mut payload = Vec::<u8>::with_capacity(payload_len);
        payload.extend_from_slice(bs.sub_slice(payload_off, bs.len()));

        Result::Ok(Option::Some(StoreObject { key, deps, payload }))
    }

    /// Encodes `(kind, deps, payload)` into a canonical envelope, writes it atomically via
    /// `fs::write_atomic`, and returns its verified `ObjectKey`.
    pub fn put(
        &self,
        kind: ObjectKind,
        deps: &[ObjectKey],
        payload: &[u8],
    ) -> (r: Result<ObjectKey, StoreError>) with World + Alloc + div
        ensures match r {
            Result::Ok(k) => k.kind == kind
                && k.digest == object_digest_spec(kind, deps.view(), payload.view()),
            Result::Err(_) => true,
        }
    {
        let key = compute_object_key(kind, deps, payload);
        let path = self.object_path(key);
        if fs::exists(path.as_str()) {
            self.record_object_in_index(key)?;
            return Result::Ok(key);
        }
        let shard_dir = self.object_shard_dir(key);
        if let Result::Err(e) = fs::create_dir_all(shard_dir.as_str()) {
            return Result::Err(StoreError::Io(e));
        }
        let env_bytes = encode_envelope_bytes(kind, deps, payload)?;
        if let Result::Err(e) = fs::write_atomic(path.as_str(), env_bytes.as_slice()) {
            return Result::Err(StoreError::Io(e));
        }
        self.record_object_in_index(key)?;
        Result::Ok(key)
    }

    /// Walks the transitive dependency graph starting from `roots` and returns every reachable
    /// `ObjectKey` in deterministic topological order (dependencies before dependents).
    pub fn closure(&self, roots: &[ObjectKey]) -> (r: Result<Vec<ObjectKey>, StoreError>) with World + Alloc + div
        ensures match r {
            Result::Ok(keys) => keys.view().len() >= roots.view().len(),
            Result::Err(_) => true,
        }
    {
        let mut state = HashMap::<ObjectKey, u8>::new();
        let mut order = Vec::<ObjectKey>::new();
        let mut stack = Vec::<(ObjectKey, bool)>::new();

        for i in 0usize..roots.len() {
            let root_key = roots[i];
            if state.contains_key(&root_key) {
                continue;
            }
            stack.push((root_key, false));
            while let Option::Some((cur, expanded)) = stack.pop() {
                if expanded {
                    let already_done = match state.get(&cur) {
                        Option::Some(st) => *st == 2u8,
                        Option::None => false,
                    };
                    if !already_done {
                        let _ = state.insert(cur, 2u8);
                        order.push(cur);
                    }
                    continue;
                }
                if state.contains_key(&cur) {
                    continue;
                }
                let obj = match self.get(cur)? {
                    Option::Some(o) => o,
                    Option::None => return Result::Err(StoreError::NotFound(cur)),
                };
                let _ = state.insert(cur, 1u8);
                stack.push((cur, true));
                let mut d_idx = obj.deps.len();
                while d_idx > 0usize
                    invariant d_idx <= obj.deps.len()
                    decreases d_idx
                {
                    d_idx -= 1usize;
                    let dep_key = obj.deps[d_idx];
                    if !state.contains_key(&dep_key) {
                        stack.push((dep_key, false));
                    }
                }
            }
        }

        if order.len() < roots.len() {
            return Result::Err(StoreError::InvalidRoot);
        }
        Result::Ok(order)
    }

    /// Atomically binds named GC root `name` to `key`.
    pub fn set_root(&self, name: &str, key: ObjectKey) -> (r: Result<(), StoreError>) with World + Alloc + div
        ensures match r {
            Result::Ok(()) | Result::Err(_) => true,
        }
    {
        if !is_valid_root_name(name) {
            return Result::Err(StoreError::InvalidRoot);
        }
        let rdir = self.roots_dir();
        if let Result::Err(e) = fs::create_dir_all(rdir.as_str()) {
            return Result::Err(StoreError::Io(e));
        }
        let rpath = self.root_file_path(name);
        let line = format_key_line(key);
        if let Result::Err(e) = fs::write_atomic(rpath.as_str(), line.as_bytes()) {
            return Result::Err(StoreError::Io(e));
        }
        self.record_root_in_index(name)
    }

    /// Reads the `ObjectKey` currently bound to named GC root `name`, or `Option::None`.
    pub fn get_root(&self, name: &str) -> (r: Result<Option<ObjectKey>, StoreError>) with World + Alloc + div
        ensures match r {
            Result::Ok(_) | Result::Err(_) => true,
        }
    {
        if !is_valid_root_name(name) {
            return Result::Err(StoreError::InvalidRoot);
        }
        let rpath = self.root_file_path(name);
        let text = match fs::read_to_string(rpath.as_str()) {
            Result::Ok(s) => s,
            Result::Err(e) => {
                if e.kind() == OsErrorKind::NotFound {
                    return Result::Ok(Option::None);
                }
                return Result::Err(StoreError::Io(e));
            }
        };
        match parse_key_line(text.as_str()) {
            Option::Some(k) => Result::Ok(Option::Some(k)),
            Option::None => Result::Err(StoreError::CorruptHeader),
        }
    }

    /// Runs mark-and-sweep garbage collection from all persisted roots, deleting unreachable objects.
    pub fn gc(&self) -> (r: Result<GcStats, StoreError>) with World + Alloc + div
        ensures match r {
            Result::Ok(_) | Result::Err(_) => true,
        }
    {
        // Phase 1: load all live GC root keys from `<root>/roots/.index`.
        let mut root_keys = Vec::<ObjectKey>::new();
        let mut root_seen = HashMap::<ObjectKey, bool>::new();
        let ridx_path = self.roots_index_path();
        if let Result::Ok(ridx_text) = fs::read_to_string(ridx_path.as_str()) {
            let names = split_nonempty_lines(ridx_text.as_str());
            for i in 0usize..names.len() {
                if let Option::Some(k) = self.get_root(names[i].as_str())? {
                    if !root_seen.contains_key(&k) {
                        let _ = root_seen.insert(k, true);
                        root_keys.push(k);
                    }
                }
            }
        }

        // Phase 2: mark every object transitively reachable from active roots.
        let mut reachable = HashMap::<ObjectKey, bool>::new();
        let live_order = self.closure(root_keys.as_slice())?;
        for i in 0usize..live_order.len() {
            let _ = reachable.insert(live_order[i], true);
        }

        // Phase 3: sweep unreachable objects recorded in `<root>/objects.index`.
        let oidx_path = self.objects_index_path();
        let oidx_text = match fs::read_to_string(oidx_path.as_str()) {
            Result::Ok(s) => s,
            Result::Err(e) => {
                if e.kind() == OsErrorKind::NotFound {
                    return Result::Ok(GcStats {
                        kept_objects: live_order.len() as u64,
                        removed_objects: 0u64,
                        freed_bytes: 0u64,
                    });
                }
                return Result::Err(StoreError::Io(e));
            }
        };

        let lines = split_nonempty_lines(oidx_text.as_str());
        let mut checked = HashMap::<ObjectKey, bool>::new();
        let mut kept_manifest = String::new();
        let mut kept_objects: u64 = 0u64;
        let mut removed_objects: u64 = 0u64;
        let mut freed_bytes: u64 = 0u64;

        for i in 0usize..lines.len() {
            let Option::Some(k) = parse_key_line(lines[i].as_str()) else {
                continue;
            };
            if checked.contains_key(&k) {
                continue;
            }
            let _ = checked.insert(k, true);

            if reachable.contains_key(&k) {
                kept_objects = kept_objects.saturating_add(1u64);
                let line = format_key_line(k);
                kept_manifest.push_str(line.as_str());
            } else {
                let p = self.object_path(k);
                let sz: u64 = match fs::open(p.as_str().as_bytes()) {
                    Result::Ok(fd) => {
                        let s = match fs::fstat(fd) {
                            Result::Ok(m) => m.size,
                            Result::Err(_) => 0u64,
                        };
                        let _ = fs::close(fd);
                        s
                    }
                    Result::Err(_) => 0u64,
                };
                match fs::remove_file(p.as_str()) {
                    Result::Ok(()) => {
                        removed_objects = removed_objects.saturating_add(1u64);
                        freed_bytes = freed_bytes.saturating_add(sz);
                    }
                    Result::Err(e) => {
                        if e.kind() != OsErrorKind::NotFound {
                            return Result::Err(StoreError::Io(e));
                        }
                    }
                }
            }
        }

        if let Result::Err(e) = fs::write_atomic(oidx_path.as_str(), kept_manifest.as_bytes()) {
            return Result::Err(StoreError::Io(e));
        }

        Result::Ok(GcStats {
            kept_objects,
            removed_objects,
            freed_bytes,
        })
    }
}

// ---- Laws -------------------------------------------------------------------------------------------

/// Every `ObjectKind` round-trips losslessly through `tag_byte` and `from_tag_byte`.
#[simp]
pub law object_kind_tag_roundtrip(k: ObjectKind)
    ensures ObjectKind::from_tag_byte(k.tag_byte()) == Option::Some(k)
    by crush([ObjectKind::tag_byte, ObjectKind::from_tag_byte]);

/// Distinct `ObjectKind`s have distinct canonical tag bytes, keeping store domains disjoint.
pub law object_kind_tag_injective(a: ObjectKind, b: ObjectKind)
    requires a.tag_byte() == b.tag_byte()
    ensures a == b
    by crush([ObjectKind::tag_byte, object_kind_tag_roundtrip]);

/// `object_digest_spec` is purely deterministic over `(kind, deps, payload)`.
pub law object_digest_deterministic(
    kind: ObjectKind,
    d1: Seq<ObjectKey>,
    d2: Seq<ObjectKey>,
    p1: Seq<u8>,
    p2: Seq<u8>,
)
    requires d1 == d2 && p1 == p2
    ensures object_digest_spec(kind, d1, p1) == object_digest_spec(kind, d2, p2)
    by crush([object_digest_spec]);
