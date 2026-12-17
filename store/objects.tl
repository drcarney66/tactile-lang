//! Content-addressed object repository (`put` / `get` / `has` / admin enumeration) (`store/objects.tl`).
//!
//! Provides:
//! - Ghost mathematical store model (`StoreEntry`, `StoreModel = Map<ObjectKey, StoreEntry>`,
//!   `store_entry_valid`, `store_well_formed`) expressing BLAKE3 content-addressing integrity;
//! - `StoreAdmin` capability effect extending `std::tools::store::Store` with key enumeration,
//!   object sizing, object deletion, and root listing/deletion for GC and nightly eviction;
//! - `CasStore`: filesystem-backed repository wrapping `std::tools::store::StoreClient` with
//!   integrity-checked `put`, `get`, `has`, typed `put_payload`/`get_payload` over all 12 object
//!   kinds of `crate::schema`, and dependency-header reads (`get_deps`);
//! - `MemStore`: verified in-memory content-addressed store backed by `HashMap<ObjectKey, StoreObject>`
//!   with struct invariant `store_well_formed(self.view())` for deterministic testing and proofs.
//!
//! All trait implementations are written by hand without `#[derive]`.

use crate::schema::{
    ObjectKey, ObjectKind, SchemaError, SchemaPayload, compute_object_key, decode_payload,
    encode_payload, object_digest_spec,
};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{isize, u8, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use lang::world::World;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::cmp::View;
use std::mem::drop;
use std::os::fs;
use std::os::io::OsErrorKind;
use std::spec::map::Map;
use std::tools::blake3::Digest;
pub use std::tools::store::{GcStats, Store, StoreClient, StoreError, StoreObject};
use tactics_api::attrs::simp;

// ---- Ghost content-addressed store model ------------------------------------------------------------

/// Ghost representation of one content-addressed store object `(kind, deps, payload)`.
pub ghost struct StoreEntry {
    /// Object kind tag.
    pub kind: ObjectKind,
    /// Ordered direct dependency keys recorded in the envelope header.
    pub deps: Seq<ObjectKey>,
    /// Canonical payload bytes.
    pub payload: Seq<u8>,
}

impl Copy for StoreEntry {
    open(pub) fn copy(&self) -> (r: StoreEntry)
        ensures r == *self
    {
        *self
    }
}

/// Ghost abstract model of a content-addressed store: finite map from `ObjectKey` to `StoreEntry`.
pub ghost type StoreModel = Map<ObjectKey, StoreEntry>;

/// Content-addressing integrity invariant for a single `(key, entry)` binding.
pub open(pub) ghost fn store_entry_valid(key: ObjectKey, entry: StoreEntry) -> Prop {
    key.kind == entry.kind && key.digest == object_digest_spec(entry.kind, entry.deps, entry.payload)
}

/// Store-wide integrity invariant: every stored object matches its `ObjectKey`'s kind and BLAKE3 digest.
pub open(pub) ghost fn store_well_formed(m: StoreModel) -> Prop {
    forall k: ObjectKey {
        match m.get(k) {
            Option::Some(e) => store_entry_valid(k, e),
            Option::None => true,
        }
    }
}

/// Pure ghost insertion of `(kind, deps, payload)` into a `StoreModel`, returning its `ObjectKey`
/// and updated map.
pub open(pub) ghost fn store_model_put(
    m: StoreModel,
    kind: ObjectKind,
    deps: Seq<ObjectKey>,
    payload: Seq<u8>,
) -> (ObjectKey, StoreModel) {
    let key = ObjectKey {
        kind,
        digest: object_digest_spec(kind, deps, payload),
    };
    let entry = StoreEntry { kind, deps, payload };
    (key, m.insert(key, entry))
}

// ---- Administrative store capability effect (GC & nightly eviction) ---------------------------------

/// Administrative store capability effect extending `std::tools::store::Store` for GC mark-sweep,
/// root enumeration, and nightly-refusal receipt eviction.
pub effect StoreAdmin {
    /// Enumerates every `ObjectKey` currently persisted across all 12 kind subdirectories.
    fn list_all_keys() -> Result<Vec<ObjectKey>, StoreError>;

    /// Enumerates every `ObjectKey` currently persisted under a single `ObjectKind`.
    fn list_keys_of_kind(kind: ObjectKind) -> (r: Result<Vec<ObjectKey>, StoreError>)
        ensures match r {
            Result::Ok(keys) => forall i in 0usize..keys.len() { keys[i].kind == kind },
            Result::Err(_) => true,
        };

    /// Returns the on-disk byte size of object `key`, or `Option::None` if absent.
    fn stat_bytes(key: ObjectKey) -> Result<Option<u64>, StoreError>;

    /// Deletes object `key` from disk and returns the number of bytes reclaimed (`0` if absent).
    fn remove_object(key: ObjectKey) -> Result<u64, StoreError>;

    /// Lists all persisted named GC roots `(root_name, target_key)`.
    fn list_roots() -> Result<Vec<(String, ObjectKey)>, StoreError>;

    /// Removes named GC root `name`, returning `true` iff a binding existed and was removed.
    fn delete_root(name: &str) -> Result<bool, StoreError>;
}

// ---- Object metadata & typed-read error -------------------------------------------------------------

/// Lightweight header metadata returned when inspecting an object without decoding its full payload.
pub struct ObjectMeta {
    /// Verified content-addressed key of the object.
    pub key: ObjectKey,
    /// Direct dependency keys recorded in the envelope header.
    pub deps: Vec<ObjectKey>,
    /// Payload byte length recorded in the envelope header.
    pub payload_len: u64,
    /// Total on-disk envelope size in bytes.
    pub disk_bytes: u64,
}

impl Drop for ObjectMeta {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ObjectMeta { key: _, deps, payload_len: _, disk_bytes: _ } = self;
        let _ = deps;
    }
}

/// Combined error returned when reading and decoding a typed 12-kind `SchemaPayload` from the store.
pub enum TypedStoreError {
    /// Underlying content-addressed store I/O or integrity error.
    Store(StoreError),
    /// Binary schema decoding error on the verified payload bytes.
    Schema(SchemaError),
}

// ---- Effectful typed `put` / `get` helpers over `Store` ---------------------------------------------

/// Encodes `payload` canonically and writes `(payload.kind(), deps, encoded)` into the active
/// `Store` capability, returning its verified `ObjectKey`.
pub fn put_typed(
    deps: &[ObjectKey],
    payload: &SchemaPayload,
) -> (r: Result<ObjectKey, StoreError>) with Store + Alloc
    ensures match r {
        Result::Ok(k) => k.kind == payload.kind(),
        Result::Err(_) => true,
    }
{
    let bytes = encode_payload(payload);
    Store::put(payload.kind(), deps, bytes.as_slice())
}

/// Reads and integrity-checks `key` from the active `Store` capability, then decodes its verified
/// bytes as a typed `SchemaPayload` matching `key.kind`.
pub fn get_typed(
    key: ObjectKey,
) -> (r: Result<Option<SchemaPayload>, TypedStoreError>) with Store + Alloc + div
    ensures match r {
        Result::Ok(Option::Some(p)) => p.kind() == key.kind,
        _ => true,
    }
{
    let obj_opt = match Store::get(key) {
        Result::Ok(o) => o,
        Result::Err(e) => return Result::Err(TypedStoreError::Store(e)),
    };
    let Option::Some(obj) = obj_opt else {
        return Result::Ok(Option::None);
    };
    match decode_payload(key.kind, obj.payload.as_slice()) {
        Result::Ok(p) => Result::Ok(Option::Some(p)),
        Result::Err(e) => Result::Err(TypedStoreError::Schema(e)),
    }
}

/// Reads only the direct dependency list of `key` from the active `Store` capability.
pub fn get_deps(key: ObjectKey) -> (r: Result<Option<Vec<ObjectKey>>, StoreError>) with Store + Alloc
    ensures match r {
        Result::Ok(_) | Result::Err(_) => true,
    }
{
    match Store::get(key)? {
        Option::Some(obj) => Result::Ok(Option::Some(obj.deps)),
        Option::None => Result::Ok(Option::None),
    }
}

// ---- Internal on-disk manifest helpers (`objects.index`) --------------------------------------------

/// Decodes an `ObjectKind` from its canonical subdirectory name (`dir_name()`).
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

/// Parses one canonical `<kind_dir> <hex64>` index line into an `ObjectKey`.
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

/// Splits UTF-8 manifest text into trimmed non-empty lines.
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

// ---- Filesystem-backed `CasStore` over `std::tools::store::StoreClient` -----------------------------

/// Filesystem-backed 12-kind content-addressed store shared across worktrees.
pub struct CasStore {
    client: StoreClient,
}

impl View for CasStore {
    ghost type V = Seq<u8>;

    ghost fn view(&self) -> Seq<u8> {
        self.client.view()
    }
}

impl Drop for CasStore {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CasStore { client } = self;
        let _ = client;
    }
}

impl CasStore {
    /// Opens or initializes a filesystem-backed 12-kind store at `root_dir`, creating all 12
    /// per-kind subdirectories and the `roots/` directory.
    pub fn open(root_dir: &str) -> (r: Result<CasStore, StoreError>) with World + Alloc + div
        ensures match r {
            Result::Ok(s) => s.root_dir().view() == root_dir.view(),
            Result::Err(_) => true,
        }
    {
        let client = StoreClient::open(root_dir)?;
        Result::Ok(CasStore { client })
    }

    /// Borrows the underlying store root directory path.
    pub fn root_dir(&self) -> (s: &str)
        ensures s.view() == self.view()
    {
        self.client.root_dir()
    }

    /// Borrows the wrapped `StoreClient`.
    pub fn client(&self) -> (c: &StoreClient)
        ensures c.view() == self.view()
    {
        &self.client
    }

    /// Checks whether object `key` is present on disk.
    pub fn has(&self, key: ObjectKey) -> (r: Result<bool, StoreError>) with World + Alloc
        ensures match r {
            Result::Ok(_) | Result::Err(_) => true,
        }
    {
        self.client.has(key)
    }

    /// Reads object `key` from disk and verifies its BLAKE3 envelope digest before returning it.
    pub fn get(&self, key: ObjectKey) -> (r: Result<Option<StoreObject>, StoreError>) with World + Alloc + div
        ensures match r {
            Result::Ok(Option::Some(obj)) => obj.key == key,
            _ => true,
        }
    {
        self.client.get(key)
    }

    /// Persists raw `(kind, deps, payload)` atomically on disk and returns its verified `ObjectKey`.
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
        self.client.put(kind, deps, payload)
    }

    /// Encodes and persists a typed `SchemaPayload` with explicit `deps`, returning its `ObjectKey`.
    pub fn put_payload(
        &self,
        deps: &[ObjectKey],
        payload: &SchemaPayload,
    ) -> (r: Result<ObjectKey, StoreError>) with World + Alloc + div
        ensures match r {
            Result::Ok(k) => k.kind == payload.kind(),
            Result::Err(_) => true,
        }
    {
        let bytes = encode_payload(payload);
        self.client.put(payload.kind(), deps, bytes.as_slice())
    }

    /// Reads, integrity-checks, and decodes a typed `SchemaPayload` from disk.
    pub fn get_payload(
        &self,
        key: ObjectKey,
    ) -> (r: Result<Option<SchemaPayload>, TypedStoreError>) with World + Alloc + div
        ensures match r {
            Result::Ok(Option::Some(p)) => p.kind() == key.kind,
            _ => true,
        }
    {
        let obj_opt = match self.client.get(key) {
            Result::Ok(o) => o,
            Result::Err(e) => return Result::Err(TypedStoreError::Store(e)),
        };
        let Option::Some(obj) = obj_opt else {
            return Result::Ok(Option::None);
        };
        match decode_payload(key.kind, obj.payload.as_slice()) {
            Result::Ok(p) => Result::Ok(Option::Some(p)),
            Result::Err(e) => Result::Err(TypedStoreError::Schema(e)),
        }
    }

    /// Reads envelope header metadata (`deps`, `payload_len`, `disk_bytes`) for `key`.
    pub fn stat_meta(&self, key: ObjectKey) -> (r: Result<Option<ObjectMeta>, StoreError>) with World + Alloc + div
        ensures match r {
            Result::Ok(Option::Some(m)) => m.key == key,
            _ => true,
        }
    {
        let Option::Some(obj) = self.client.get(key.copy())? else {
            return Result::Ok(Option::None);
        };
        let payload_len = obj.payload.len() as u64;
        let fallback_bytes = 29u64
            .saturating_add((obj.deps.len() as u64).saturating_mul(33u64))
            .saturating_add(payload_len);
        let disk_bytes = match self.stat_bytes(key)? {
            Option::Some(n) => n,
            Option::None => fallback_bytes,
        };
        Result::Ok(Option::Some(ObjectMeta {
            key: obj.key,
            deps: obj.deps,
            payload_len,
            disk_bytes,
        }))
    }

    /// Returns the total on-disk byte size of `key`, or `Option::None` if absent.
    pub fn stat_bytes(&self, key: ObjectKey) -> (r: Result<Option<u64>, StoreError>) with World + Alloc
        ensures match r {
            Result::Ok(_) | Result::Err(_) => true,
        }
    {
        let p = self.client.object_path(key);
        match fs::File::open(p.as_str()) {
            Result::Ok(f) => {
                let meta_res = f.metadata();
                drop(f);
                match meta_res {
                    Result::Ok(meta) => Result::Ok(Option::Some(meta.size)),
                    Result::Err(e) => Result::Err(StoreError::Io(e)),
                }
            }
            Result::Err(e) => {
                if e.kind() == OsErrorKind::NotFound {
                    Result::Ok(Option::None)
                } else {
                    Result::Err(StoreError::Io(e))
                }
            }
        }
    }

    /// Removes object `key` from disk via `fs::remove_file`, returning bytes reclaimed (`0` if absent).
    pub fn remove_object(&self, key: ObjectKey) -> (r: Result<u64, StoreError>) with World + Alloc
        ensures match r {
            Result::Ok(_) | Result::Err(_) => true,
        }
    {
        let p = self.client.object_path(key);
        if !fs::exists(p.as_str()) {
            return Result::Ok(0u64);
        }
        let bytes = match self.stat_bytes(key)? {
            Option::Some(n) => n,
            Option::None => 0u64,
        };
        match fs::remove_file(p.as_str()) {
            Result::Ok(()) => Result::Ok(bytes),
            Result::Err(e) => Result::Err(StoreError::Io(e)),
        }
    }

    /// Enumerates every `ObjectKey` currently on disk under a single `ObjectKind`.
    pub fn list_keys_of_kind(&self, kind: ObjectKind) -> (r: Result<Vec<ObjectKey>, StoreError>) with World + Alloc + div
        ensures match r {
            Result::Ok(keys) => forall i in 0usize..keys.len() { keys[i].kind == kind },
            Result::Err(_) => true,
        }
    {
        let all = self.list_all_keys()?;
        let mut out = Vec::<ObjectKey>::new();
        for i in 0usize..all.len()
            invariant forall j in 0usize..out.len() { out[j].kind == kind }
        {
            let k = all[i].copy();
            if k.kind == kind {
                out.push(k);
            }
        }
        Result::Ok(out)
    }

    /// Enumerates every `ObjectKey` currently on disk across all 12 object kinds.
    pub fn list_all_keys(&self) -> (r: Result<Vec<ObjectKey>, StoreError>) with World + Alloc + div
        ensures match r {
            Result::Ok(_) | Result::Err(_) => true,
        }
    {
        let root = self.client.root_dir();
        let max_len: usize = isize::MAX.cast_unsigned();
        if root.len() > (max_len - 14usize) {
            return Result::Err(StoreError::CorruptHeader);
        }
        let mut idx_path = String::with_capacity(root.len() + 14usize);
        idx_path.push_str(root);
        idx_path.push_str("/objects.index");

        let text = match fs::read_to_string(idx_path.as_str()) {
            Result::Ok(s) => s,
            Result::Err(e) => {
                if e.kind() == OsErrorKind::NotFound {
                    return Result::Ok(Vec::<ObjectKey>::new());
                }
                return Result::Err(StoreError::Io(e));
            }
        };

        let lines = split_nonempty_lines(text.as_str());
        let mut seen = HashMap::<ObjectKey, bool>::new();
        let mut out = Vec::<ObjectKey>::new();
        for i in 0usize..lines.len() {
            let Option::Some(k) = parse_key_line(lines[i].as_str()) else {
                continue;
            };
            if seen.contains_key(&k) {
                continue;
            }
            let _ = seen.insert(k.copy(), true);
            let p = self.client.object_path(k.copy());
            if fs::exists(p.as_str()) {
                out.push(k);
            }
        }
        Result::Ok(out)
    }
}

// ---- Verified in-memory store (`MemStore`) ----------------------------------------------------------

/// In-memory content-addressed store maintaining `store_well_formed(self.view())` as an invariant.
///
/// Used for unit tests, hermetic store-isolation checks (`tests/store/`), and deterministic
/// `Store` / `StoreAdmin` effect handlers.
pub struct MemStore {
    objects: HashMap<ObjectKey, StoreObject>,
    roots: HashMap<String, ObjectKey>,
    ghost model: StoreModel,
} invariant {
    store_well_formed(self.model)
        && (self.objects.view().len() == self.model.len())
        && (forall k: ObjectKey {
            match (self.objects.view().get(k), self.model.get(k)) {
                (Option::Some(obj), Option::Some(ent)) =>
                    obj.key == k
                        && obj.deps.view() == ent.deps
                        && obj.payload.view() == ent.payload,
                (Option::None, Option::None) => true,
                _ => false,
            }
        })
}

impl View for MemStore {
    ghost type V = StoreModel;

    ghost fn view(&self) -> StoreModel {
        self.model
    }
}

impl Drop for MemStore {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let MemStore { objects, roots, ghost model: _ } = self;
        let _ = (objects, roots);
    }
}

impl MemStore {
    /// Creates an empty in-memory content-addressed store without allocating.
    pub fn new() -> (s: MemStore)
        ensures s.view() == Map::empty() && s.object_count() == 0usize && s.root_count() == 0usize
    {
        MemStore {
            objects: HashMap::new(),
            roots: HashMap::new(),
            ghost model: Map::empty(),
        }
    }

    /// Number of objects currently held in `self`.
    pub fn object_count(&self) -> (n: usize)
        ensures (n as Nat) == self.view().len()
    {
        self.objects.len()
    }

    /// Ghost view of named GC roots currently bound in `self`.
    pub ghost fn roots_view(&self) -> Map<String, ObjectKey> {
        self.roots.view()
    }

    /// Number of named GC roots currently bound in `self`.
    pub fn root_count(&self) -> (n: usize)
        ensures (n as Nat) == self.roots_view().len()
    {
        self.roots.len()
    }

    /// Checks whether object `key` exists in `self`.
    pub fn has(&self, key: ObjectKey) -> (found: bool)
        ensures found == self.view().contains_key(key)
    {
        self.objects.contains_key(&key)
    }

    /// Inserts `(kind, deps, payload)` under its canonical BLAKE3 `ObjectKey`, returning the key.
    pub fn put(
        &mut self,
        kind: ObjectKind,
        deps: &[ObjectKey],
        payload: &[u8],
    ) -> (key: ObjectKey) with Alloc
        ensures key.kind == kind && key.digest == object_digest_spec(kind, deps.view(), payload.view())
        ensures self.view() == store_model_put(old(self).view(), kind, deps.view(), payload.view()).1
    {
        let key = compute_object_key(kind, deps, payload);
        let mut deps_vec = Vec::<ObjectKey>::with_capacity(deps.len());
        deps_vec.extend_from_slice(deps);
        let mut payload_vec = Vec::<u8>::with_capacity(payload.len());
        payload_vec.extend_from_slice(payload);
        let obj = StoreObject {
            key: key.copy(),
            deps: deps_vec,
            payload: payload_vec,
        };
        let _ = self.objects.insert(key.copy(), obj);
        ghost {
            let entry = StoreEntry {
                kind,
                deps: deps.view(),
                payload: payload.view(),
            };
            self.model = self.model.insert(key, entry);
        }
        key
    }

    /// Borrows the stored `StoreObject` for `key`, or `Option::None` if absent.
    pub fn get_ref(&self, key: ObjectKey) -> (r: Option<&StoreObject>)
        ensures r.is_some() == self.view().contains_key(key)
    {
        self.objects.get(&key)
    }

    /// Deletes object `key` from `self`, returning its reclaimed payload length (`0` if absent).
    pub fn remove_object(&mut self, key: ObjectKey) -> (freed: u64) with Alloc
        ensures self.view() == old(self).view().remove(key)
        ensures !old(self).view().contains_key(key) ==> freed == 0u64
    {
        match self.objects.remove(&key) {
            Option::Some(obj) => {
                let n = obj.payload.len() as u64;
                ghost {
                    self.model = self.model.remove(key);
                }
                n
            }
            Option::None => 0u64,
        }
    }

    /// Binds named GC root `name` to `key`.
    pub fn set_root(&mut self, name: &str, key: ObjectKey) with Alloc
        ensures self.view() == old(self).view()
    {
        let k = String::from_str(name);
        let _ = self.roots.insert(k, key);
    }

    /// Looks up named GC root `name`.
    pub fn get_root(&self, name: &str) -> (r: Option<ObjectKey>) with Alloc
        ensures true
    {
        let k = String::from_str(name);
        match self.roots.get(&k) {
            Option::Some(ok) => Option::Some(ok.copy()),
            Option::None => Option::None,
        }
    }
}

// ---- Soundness & content-addressing laws ------------------------------------------------------------

/// The empty `StoreModel` is trivially well-formed.
#[simp]
pub law empty_store_well_formed()
    ensures store_well_formed(Map::empty())
    by crush([store_well_formed, Map::get_empty]);

/// Inserting any `(kind, deps, payload)` into a well-formed `StoreModel` preserves
/// `store_well_formed` and makes the entry immediately retrievable at its returned `ObjectKey`.
pub law store_model_put_preserves_wf(
    m: StoreModel,
    kind: ObjectKind,
    deps: Seq<ObjectKey>,
    payload: Seq<u8>,
)
    requires store_well_formed(m)
    ensures {
        let (k, m2) = store_model_put(m, kind, deps, payload);
        store_well_formed(m2)
            && m2.get(k) == Option::Some(StoreEntry { kind, deps, payload })
            && store_entry_valid(k, StoreEntry { kind, deps, payload })
    }
    by crush([store_well_formed, store_model_put, store_entry_valid, Map::get_insert]);

/// Putting identical `(kind, deps, payload)` twice is idempotent on both `ObjectKey` and `StoreModel`.
pub law store_model_put_idempotent(
    m: StoreModel,
    kind: ObjectKind,
    deps: Seq<ObjectKey>,
    payload: Seq<u8>,
)
    ensures {
        let (k1, m1) = store_model_put(m, kind, deps, payload);
        let (k2, m2) = store_model_put(m1, kind, deps, payload);
        k1 == k2 && m1 == m2
    }
    by crush([store_model_put, Map::insert_overwrite]);

/// Removing any key from a well-formed `StoreModel` preserves `store_well_formed`.
pub law store_model_remove_preserves_wf(m: StoreModel, key: ObjectKey)
    requires store_well_formed(m)
    ensures store_well_formed(m.remove(key))
    by crush([store_well_formed, Map::get_remove]);
