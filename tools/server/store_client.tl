//! Local + remote mirror content-addressed store synchronization (`tools/server/store_client.tl`).:
//!
//! - One content-addressed store per user shared across local worktrees (`CasStore`), with named
//!   per-worktree GC roots (`store::roots`) preventing live worktree artifacts from being swept.
//! - Optional `remote` remote mirror (`RemoteMirrorConfig`) synchronizing hermetic objects and
//!   verification receipts across machines:
//!   - Every object pulled from the mirror is BLAKE3-verified via `compute_object_key` before
//!     entering the local store (the remote mirror is strictly untrusted).
//!   - Remote `x86_64-linux` receipts count toward `PerCommit` / `Nightly` gates ONLY once the
//!     `x86_64` checker pin gate has passed parity against `aarch64-macos`,
//!     and NEVER satisfy `GateKind::Release`.
//! - Integrates the deterministic proof-failure cache (`store::failures::FailureIndex`), enforcing
//!   that wall-clock watchdog kills (`FailureOutcome::WallTimeoutNotCached`) are never cached.
//! - Propagates nightly-refusal evictions (`store::receipts::evict_on_nightly_refusal`) locally and
//!   optionally to the mirror so tainted workspace images and dependent receipts are purged.

use kernel::receipts::{CheckMode, GateExpectation, GateKind, Receipt, receipt_satisfies_gate};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::Prop;
use lang::int::{u8, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use lang::world::World;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::Trace;
use std::os::time::Duration;
use std::tools::blake3::Digest;
use store::closure::{ClosureError, DEFAULT_MAX_CLOSURE_NODES, DepClosure, build_closure};
use store::failures::{
    FailureCacheEntry, FailureIndex, FailureOutcome, lookup_failure_covering_budget, record_failure,
    is_cacheable_failure,
};
use store::gc::{GcPolicy, GcReport, run_gc_all_roots};
use store::objects::{
    CasStore, Store, StoreAdmin, StoreError, StoreObject, TypedStoreError, get_typed, put_typed,
};
use store::receipts::{
    EvictionReport, ReceiptHit, ReceiptMatchMiss, evict_on_nightly_refusal, lookup_receipt,
    match_receipt_closed, store_receipt,
};
use store::roots::{ROOT_PREFIX_WORKTREE, RootEntry, RootKind, bind_root, validate_root_name};
use store::schema::{
    ObjectKey, ObjectKind, ProofFailureKey, ReceiptRecord, SchemaPayload, compute_object_key,
    object_digest_spec,
};
use tactics_api::attrs::simp;

// ---- Remote Mirror Policy & Synchronization Types ----------------------------------------------------

/// Direction of mirror synchronization between local user store and remote `remote` mirror.
pub enum SyncDirection {
    /// Pull missing objects from `remote` into local store without pushing local writes.
    PullOnly,
    /// Push newly produced local objects to `remote` without pulling remote objects.
    PushOnly,
    /// Bidirectional synchronization: pull on miss and push verified local artifacts.
    Bidirectional,
}

impl Copy for SyncDirection {
    open(pub) fn copy(&self) -> (r: SyncDirection)
        ensures r == *self
    {
        match self {
            SyncDirection::PullOnly => SyncDirection::PullOnly,
            SyncDirection::PushOnly => SyncDirection::PushOnly,
            SyncDirection::Bidirectional => SyncDirection::Bidirectional,
        }
    }
}

impl Clone for SyncDirection {
    open(pub) fn clone(&self) -> (c: SyncDirection)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for SyncDirection {
    open(pub) fn eq(&self, other: &SyncDirection) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (SyncDirection::PullOnly, SyncDirection::PullOnly)
            | (SyncDirection::PushOnly, SyncDirection::PushOnly)
            | (SyncDirection::Bidirectional, SyncDirection::Bidirectional) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([SyncDirection::eq]);
}

/// Configuration for the remote `remote` mirror store.
pub struct RemoteMirrorConfig {
    /// Remote host/endpoint URI (e.g. `"ssh://remote/var/cache/tactile/store"`).
    pub endpoint: String,
    /// Synchronization policy (`PullOnly`, `PushOnly`, or `Bidirectional`).
    pub direction: SyncDirection,
    /// Per-RPC network timeout (advisory; offline mirror degrades cleanly to local store).
    pub rpc_timeout: Duration,
    /// Whether `remote`'s pinned `x86_64-linux` `lean-gen` build passed parity vs `aarch64-macos`:
    /// false => remote receipts are advice-only for gates.
    pub x86_64_pin_gate_verified: bool,
    /// Whether to mirror `ObjectKind::ProofFailure` records alongside proofs and objects.
    pub mirror_failures: bool,
}

impl Drop for RemoteMirrorConfig {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let RemoteMirrorConfig {
            endpoint,
            direction: _,
            rpc_timeout: _,
            x86_64_pin_gate_verified: _,
            mirror_failures: _,
        } = self;
        let _ = endpoint;
    }
}

/// Low-level transport errors returned by the `StoreSyncTransport` remote mirror capability.
pub enum MirrorTransportErr {
    /// `remote` host is unreachable or offline (per-commit builds fall back to local checking).
    Unreachable,
    /// Remote RPC exceeded `RemoteMirrorConfig::rpc_timeout`.
    TimedOut,
    /// Remote peer rejected authentication or permission.
    Unauthorized,
    /// Wire framing or protocol error from remote store service.
    ProtocolError,
    /// Pulled object failed local BLAKE3 digest verification (`computed != requested`).
    IntegrityMismatch {
        /// Key requested by the build server.
        expected: ObjectKey,
        /// Actual digest computed locally over the received envelope.
        actual: Digest,
    },
}

impl Copy for MirrorTransportErr {
    open(pub) fn copy(&self) -> (r: MirrorTransportErr)
        ensures r == *self
    {
        match self {
            MirrorTransportErr::Unreachable => MirrorTransportErr::Unreachable,
            MirrorTransportErr::TimedOut => MirrorTransportErr::TimedOut,
            MirrorTransportErr::Unauthorized => MirrorTransportErr::Unauthorized,
            MirrorTransportErr::ProtocolError => MirrorTransportErr::ProtocolError,
            MirrorTransportErr::IntegrityMismatch { expected, actual } => {
                MirrorTransportErr::IntegrityMismatch {
                    expected: expected.copy(),
                    actual: actual.copy(),
                }
            }
        }
    }
}

impl Clone for MirrorTransportErr {
    open(pub) fn clone(&self) -> (c: MirrorTransportErr)
        ensures c == *self
    {
        self.copy()
    }
}

/// Capability effect isolating network/SSH communication with the remote `remote` mirror store.
pub effect StoreSyncTransport {
    /// Returns `true` iff the configured remote `remote` endpoint is currently reachable.
    fn remote_reachable(endpoint: &str) -> bool;

    /// Batch presence probe on `remote`, returning the subset of `keys` already present remotely.
    fn probe_remote_has(
        endpoint: &str,
        keys: &[ObjectKey],
    ) -> Result<Vec<ObjectKey>, MirrorTransportErr>;

    /// Fetches raw `(deps, payload)` for `key` from `remote` (untrusted until BLAKE3-verified locally).
    fn fetch_remote_object(
        endpoint: &str,
        key: ObjectKey,
    ) -> Result<Option<(Vec<ObjectKey>, Vec<u8>)>, MirrorTransportErr>;

    /// Pushes one local content-addressed `StoreObject` to `remote`.
    fn push_remote_object(endpoint: &str, obj: &StoreObject) -> Result<(), MirrorTransportErr>;

    /// Requests eviction of tainted receipt/certificate keys on `remote` after a nightly refusal.
    fn evict_remote_keys(
        endpoint: &str,
        keys: &[ObjectKey],
    ) -> Result<u64, MirrorTransportErr>;
}

/// Combined error returned by `ServerStoreClient` local + mirror operations.
pub enum ServerStoreErr {
    /// Local content-addressed store I/O, integrity, or root error.
    Local(StoreError),
    /// Typed schema decoding error on a local or pulled store object.
    Typed(TypedStoreError),
    /// Closure walk failure (missing dependency, cycle, or node budget).
    Closure(ClosureError),
    /// Remote `remote` mirror transport or integrity failure.
    Mirror(MirrorTransportErr),
    /// Remote mirror was not configured on this `ServerStoreClient`.
    MirrorNotConfigured,
}

/// Cumulative synchronization counters maintained by `ServerStoreClient`.
pub struct SyncStats {
    /// Lookups satisfied directly from the local user store.
    pub local_hits: u64,
    /// Lookups satisfied by pulling and BLAKE3-verifying an object from `remote`.
    pub mirror_pulls: u64,
    /// Local objects uploaded to `remote`.
    pub mirror_pushes: u64,
    /// Objects rejected because the remote mirror returned corrupt bytes.
    pub mirror_integrity_rejects: u64,
    /// Mirror RPCs skipped or degraded cleanly because `remote` was offline.
    pub mirror_offline_fallbacks: u64,
}

impl Copy for SyncStats {
    open(pub) fn copy(&self) -> (r: SyncStats)
        ensures r == *self
    {
        SyncStats {
            local_hits: self.local_hits,
            mirror_pulls: self.mirror_pulls,
            mirror_pushes: self.mirror_pushes,
            mirror_integrity_rejects: self.mirror_integrity_rejects,
            mirror_offline_fallbacks: self.mirror_offline_fallbacks,
        }
    }
}

impl Clone for SyncStats {
    open(pub) fn clone(&self) -> (c: SyncStats)
        ensures c == *self
    {
        self.copy()
    }
}

impl SyncStats {
    /// Constructs zeroed synchronization statistics.
    pub open(pub) fn zero() -> (s: SyncStats)
        ensures s.local_hits == 0u64
            && s.mirror_pulls == 0u64
            && s.mirror_pushes == 0u64
            && s.mirror_integrity_rejects == 0u64
            && s.mirror_offline_fallbacks == 0u64
    {
        SyncStats {
            local_hits: 0u64,
            mirror_pulls: 0u64,
            mirror_pushes: 0u64,
            mirror_integrity_rejects: 0u64,
            mirror_offline_fallbacks: 0u64,
        }
    }
}

/// Summary of one closure push or pull synchronization batch against `remote`.
pub struct ClosureSyncReport {
    /// Total objects in the topological dependency closure.
    pub closure_objects: u64,
    /// Objects transferred over the wire in this batch.
    pub transferred_objects: u64,
    /// Objects already present at the destination and skipped.
    pub skipped_present: u64,
    /// True when `remote` was unreachable and synchronization was skipped cleanly.
    pub degraded_offline: bool,
}

impl Copy for ClosureSyncReport {
    open(pub) fn copy(&self) -> (r: ClosureSyncReport)
        ensures r == *self
    {
        ClosureSyncReport {
            closure_objects: self.closure_objects,
            transferred_objects: self.transferred_objects,
            skipped_present: self.skipped_present,
            degraded_offline: self.degraded_offline,
        }
    }
}

impl Clone for ClosureSyncReport {
    open(pub) fn clone(&self) -> (c: ClosureSyncReport)
        ensures c == *self
    {
        self.copy()
    }
}

// ---- Mirror Gate Policy & Integrity Helpers ---------------------------------------------------------

/// Whether a receipt produced on remote `remote` (`x86_64-linux`) may count toward `gate`.
///
/// - `GateKind::Release`: NEVER accepts any cached or mirrored receipt (`false`).
/// - `GateKind::PerCommit` / `GateKind::Nightly`: requires `cfg.x86_64_pin_gate_verified` AND
///   `mode == CheckMode::FreshProcess`.
/// - `GateKind::EditLoop`: requires `receipt_satisfies_gate(mode, GateKind::EditLoop)`.
pub open(pub) fn remote_receipt_counts_for_gate(
    cfg: &RemoteMirrorConfig,
    mode: CheckMode,
    gate: GateKind,
) -> (ok: bool)
    ensures (gate == GateKind::Release) ==> !ok
    ensures ((gate == GateKind::PerCommit || gate == GateKind::Nightly) && !cfg.x86_64_pin_gate_verified)
        ==> !ok
    ensures ok ==> receipt_satisfies_gate(mode, gate)
{
    match gate {
        GateKind::Release => false,
        GateKind::PerCommit | GateKind::Nightly => {
            cfg.x86_64_pin_gate_verified && receipt_satisfies_gate(mode, gate)
        }
        GateKind::EditLoop => receipt_satisfies_gate(mode, GateKind::EditLoop),
    }
}

/// Verifies that raw `(deps, payload)` pulled from an untrusted mirror matches `expected` under
/// canonical BLAKE3 envelope hashing before writing into the local store.
pub fn verify_pulled_object(
    expected: ObjectKey,
    deps: &[ObjectKey],
    payload: &[u8],
) -> (r: Result<ObjectKey, MirrorTransportErr>)
    ensures match r {
        Result::Ok(k) => k == expected
            && k.digest == object_digest_spec(expected.kind, deps.view(), payload.view()),
        Result::Err(_) => true,
    }
{
    let computed = compute_object_key(expected.kind, deps, payload);
    if computed.digest != expected.digest {
        return Result::Err(MirrorTransportErr::IntegrityMismatch {
            expected,
            actual: computed.digest,
        });
    }
    Result::Ok(computed)
}

// ---- `ServerStoreClient` (Local User Store + Optional Remote Mirror) ---------------------------------

/// Build-server store client unifying the shared per-user local `CasStore`, deterministic
/// proof-failure index (`FailureIndex`), worktree GC roots, and optional `remote` mirror.
pub struct ServerStoreClient {
    local: CasStore,
    mirror: Option<RemoteMirrorConfig>,
    failure_index: FailureIndex,
    stats: SyncStats,
}

impl Drop for ServerStoreClient {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ServerStoreClient { local, mirror, failure_index, stats: _ } = self;
        let _ = (local, mirror, failure_index);
    }
}

impl ServerStoreClient {
    /// Opens a `ServerStoreClient` backed by the per-user shared local `CasStore` at `root_dir`.
    pub fn open_local(root_dir: &str) -> (r: Result<ServerStoreClient, ServerStoreErr>) with World + Alloc + div
        ensures match r {
            Result::Ok(c) => c.mirror_config().is_none() && c.stats().local_hits == 0u64,
            Result::Err(_) => true,
        }
    {
        let local = match CasStore::open(root_dir) {
            Result::Ok(s) => s,
            Result::Err(e) => return Result::Err(ServerStoreErr::Local(e)),
        };
        Result::Ok(ServerStoreClient {
            local,
            mirror: Option::None,
            failure_index: FailureIndex::new(),
            stats: SyncStats::zero(),
        })
    }

    /// Attaches or replaces the remote `remote` mirror configuration on `self`.
    pub fn attach_remote_mirror(&mut self, cfg: RemoteMirrorConfig) with Alloc
        ensures self.mirror_config().is_some()
    {
        self.mirror = Option::Some(cfg);
    }

    /// Borrows the wrapped local `CasStore`.
    pub fn local(&self) -> (s: &CasStore)
        ensures true
    {
        &self.local
    }

    /// Borrows the optional `RemoteMirrorConfig`.
    pub fn mirror_config(&self) -> (m: Option<&RemoteMirrorConfig>)
        ensures true
    {
        match &self.mirror {
            Option::Some(c) => Option::Some(c),
            Option::None => Option::None,
        }
    }

    /// Returns a copy of the cumulative local/mirror synchronization counters.
    pub fn stats(&self) -> (s: SyncStats)
        ensures true
    {
        self.stats.copy()
    }

    /// Fetches `key` from the local `Store`, falling back to `remote` when configured with pull
    /// enabled and strictly verifying BLAKE3 envelope integrity before persisting locally.
    pub fn get_local_or_pull(
        &mut self,
        key: ObjectKey,
    ) -> (r: Result<Option<StoreObject>, ServerStoreErr>)
        with Store + StoreSyncTransport + Trace + Alloc + div
        ensures match r {
            Result::Ok(Option::Some(obj)) => obj.key == key,
            _ => true,
        }
    {
        match Store::get(key.copy()) {
            Result::Ok(Option::Some(obj)) => {
                self.stats.local_hits = self.stats.local_hits.saturating_add(1u64);
                return Result::Ok(Option::Some(obj));
            }
            Result::Ok(Option::None) => {}
            Result::Err(e) => return Result::Err(ServerStoreErr::Local(e)),
        }

        let endpoint = match &self.mirror {
            Option::Some(cfg) => {
                if cfg.direction == SyncDirection::PushOnly {
                    return Result::Ok(Option::None);
                }
                String::from_str(cfg.endpoint.as_str())
            }
            Option::None => return Result::Ok(Option::None),
        };

        if !StoreSyncTransport::remote_reachable(endpoint.as_str()) {
            self.stats.mirror_offline_fallbacks = self.stats.mirror_offline_fallbacks.saturating_add(1u64);
            return Result::Ok(Option::None);
        }

        let fetched = match StoreSyncTransport::fetch_remote_object(endpoint.as_str(), key.copy()) {
            Result::Ok(opt) => opt,
            Result::Err(MirrorTransportErr::Unreachable) | Result::Err(MirrorTransportErr::TimedOut) => {
                self.stats.mirror_offline_fallbacks = self.stats.mirror_offline_fallbacks.saturating_add(1u64);
                return Result::Ok(Option::None);
            }
            Result::Err(e) => return Result::Err(ServerStoreErr::Mirror(e)),
        };

        let Option::Some((deps, payload)) = fetched else {
            return Result::Ok(Option::None);
        };

        let verified_key = match verify_pulled_object(key.copy(), deps.as_slice(), payload.as_slice()) {
            Result::Ok(k) => k,
            Result::Err(e) => {
                self.stats.mirror_integrity_rejects = self.stats.mirror_integrity_rejects.saturating_add(1u64);
                return Result::Err(ServerStoreErr::Mirror(e));
            }
        };

        match Store::put(verified_key.kind, deps.as_slice(), payload.as_slice()) {
            Result::Ok(_) => {}
            Result::Err(e) => return Result::Err(ServerStoreErr::Local(e)),
        }
        self.stats.mirror_pulls = self.stats.mirror_pulls.saturating_add(1u64);
        Trace::label("store_client:mirror_pull");
        Result::Ok(Option::Some(StoreObject {
            key: verified_key,
            deps,
            payload,
        }))
    }

    /// Stores a typed 12-kind `SchemaPayload` locally and optionally mirrors it to `remote`
    /// when `SyncDirection` allows pushing.
    pub fn put_typed_and_mirror(
        &mut self,
        deps: &[ObjectKey],
        payload: &SchemaPayload,
    ) -> (r: Result<ObjectKey, ServerStoreErr>)
        with Store + StoreSyncTransport + Trace + Alloc + div
        ensures match r {
            Result::Ok(k) => k.kind == payload.kind(),
            Result::Err(_) => true,
        }
    {
        let key = match put_typed(deps, payload) {
            Result::Ok(k) => k,
            Result::Err(e) => return Result::Err(ServerStoreErr::Local(e)),
        };

        let push_endpoint = match &self.mirror {
            Option::Some(cfg) => {
                let allow_dir = cfg.direction == SyncDirection::PushOnly
                    || cfg.direction == SyncDirection::Bidirectional;
                let allow_kind = payload.kind() != ObjectKind::ProofFailure || cfg.mirror_failures;
                if allow_dir && allow_kind {
                    Option::Some(String::from_str(cfg.endpoint.as_str()))
                } else {
                    Option::None
                }
            }
            Option::None => Option::None,
        };

        if let Option::Some(endpoint) = push_endpoint {
            if !StoreSyncTransport::remote_reachable(endpoint.as_str()) {
                self.stats.mirror_offline_fallbacks = self.stats.mirror_offline_fallbacks.saturating_add(1u64);
            } else {
                match Store::get(key.copy()) {
                    Result::Ok(Option::Some(obj)) => {
                        match StoreSyncTransport::push_remote_object(endpoint.as_str(), &obj) {
                            Result::Ok(()) => {
                                self.stats.mirror_pushes = self.stats.mirror_pushes.saturating_add(1u64);
                                Trace::label("store_client:mirror_push");
                            }
                            Result::Err(MirrorTransportErr::Unreachable)
                            | Result::Err(MirrorTransportErr::TimedOut) => {
                                self.stats.mirror_offline_fallbacks =
                                    self.stats.mirror_offline_fallbacks.saturating_add(1u64);
                            }
                            Result::Err(e) => return Result::Err(ServerStoreErr::Mirror(e)),
                        }
                    }
                    Result::Ok(Option::None) => {}
                    Result::Err(e) => return Result::Err(ServerStoreErr::Local(e)),
                }
            }
        }
        Result::Ok(key)
    }

    /// Reads and decodes a typed 12-kind `SchemaPayload`, pulling from `remote` on local miss.
    pub fn get_typed_local_or_pull(
        &mut self,
        key: ObjectKey,
    ) -> (r: Result<Option<SchemaPayload>, ServerStoreErr>)
        with Store + StoreSyncTransport + Trace + Alloc + div
        ensures match r {
            Result::Ok(Option::Some(p)) => p.kind() == key.kind,
            _ => true,
        }
    {
        match get_typed(key.copy()) {
            Result::Ok(Option::Some(p)) => {
                self.stats.local_hits = self.stats.local_hits.saturating_add(1u64);
                return Result::Ok(Option::Some(p));
            }
            Result::Ok(Option::None) => {}
            Result::Err(e) => return Result::Err(ServerStoreErr::Typed(e)),
        }
        let Option::Some(_pulled) = self.get_local_or_pull(key.copy())? else {
            return Result::Ok(Option::None);
        };
        match get_typed(key) {
            Result::Ok(opt) => Result::Ok(opt),
            Result::Err(e) => Result::Err(ServerStoreErr::Typed(e)),
        }
    }

    /// Pushes the entire topological transitive dependency closure of `roots` to `remote`
    /// (probe-skipping objects already present remotely and degrading cleanly if offline).
    pub fn sync_closure_to_remote(
        &mut self,
        roots: &[ObjectKey],
    ) -> (r: Result<ClosureSyncReport, ServerStoreErr>)
        with Store + StoreSyncTransport + Trace + Alloc + div
        requires roots.len() <= DEFAULT_MAX_CLOSURE_NODES
        ensures match r {
            Result::Ok(rep) => rep.transferred_objects + rep.skipped_present <= rep.closure_objects
                || rep.degraded_offline,
            Result::Err(_) => true,
        }
    {
        let (endpoint, direction, mirror_failures) = match &self.mirror {
            Option::Some(cfg) => (
                String::from_str(cfg.endpoint.as_str()),
                cfg.direction,
                cfg.mirror_failures,
            ),
            Option::None => return Result::Err(ServerStoreErr::MirrorNotConfigured),
        };
        let closure: DepClosure = match build_closure(roots, DEFAULT_MAX_CLOSURE_NODES) {
            Result::Ok(c) => c,
            Result::Err(e) => return Result::Err(ServerStoreErr::Closure(e)),
        };
        let total_objs = closure.topo_order.len() as u64;
        if direction == SyncDirection::PullOnly {
            return Result::Ok(ClosureSyncReport {
                closure_objects: total_objs,
                transferred_objects: 0u64,
                skipped_present: 0u64,
                degraded_offline: false,
            });
        }
        if !StoreSyncTransport::remote_reachable(endpoint.as_str()) {
            self.stats.mirror_offline_fallbacks = self.stats.mirror_offline_fallbacks.saturating_add(1u64);
            return Result::Ok(ClosureSyncReport {
                closure_objects: total_objs,
                transferred_objects: 0u64,
                skipped_present: 0u64,
                degraded_offline: true,
            });
        }
        let remote_present = match StoreSyncTransport::probe_remote_has(
            endpoint.as_str(),
            closure.topo_order.as_slice(),
        ) {
            Result::Ok(ks) => ks,
            Result::Err(MirrorTransportErr::Unreachable) | Result::Err(MirrorTransportErr::TimedOut) => {
                self.stats.mirror_offline_fallbacks = self.stats.mirror_offline_fallbacks.saturating_add(1u64);
                return Result::Ok(ClosureSyncReport {
                    closure_objects: total_objs,
                    transferred_objects: 0u64,
                    skipped_present: 0u64,
                    degraded_offline: true,
                });
            }
            Result::Err(e) => return Result::Err(ServerStoreErr::Mirror(e)),
        };

        let mut present_set = HashMap::<ObjectKey, bool>::with_capacity(remote_present.len());
        for i in 0usize..remote_present.len() {
            let _ = present_set.insert(remote_present[i].copy(), true);
        }

        let mut transferred: u64 = 0u64;
        let mut skipped: u64 = 0u64;
        for i in 0usize..closure.topo_order.len()
            invariant transferred + skipped <= (i as u64)
        {
            let k = closure.topo_order[i].copy();
            if present_set.contains_key(&k) {
                skipped += 1u64;
                continue;
            }
            if k.kind == ObjectKind::ProofFailure && !mirror_failures {
                continue;
            }
            let obj_opt = match Store::get(k.copy()) {
                Result::Ok(o) => o,
                Result::Err(e) => return Result::Err(ServerStoreErr::Local(e)),
            };
            let Option::Some(obj) = obj_opt else {
                return Result::Err(ServerStoreErr::Local(StoreError::NotFound(k)));
            };
            match StoreSyncTransport::push_remote_object(endpoint.as_str(), &obj) {
                Result::Ok(()) => {
                    transferred += 1u64;
                    self.stats.mirror_pushes = self.stats.mirror_pushes.saturating_add(1u64);
                }
                Result::Err(MirrorTransportErr::Unreachable) | Result::Err(MirrorTransportErr::TimedOut) => {
                    self.stats.mirror_offline_fallbacks =
                        self.stats.mirror_offline_fallbacks.saturating_add(1u64);
                    return Result::Ok(ClosureSyncReport {
                        closure_objects: total_objs,
                        transferred_objects: transferred,
                        skipped_present: skipped,
                        degraded_offline: true,
                    });
                }
                Result::Err(e) => return Result::Err(ServerStoreErr::Mirror(e)),
            }
        }
        Trace::label("store_client:sync_closure_to_remote");
        Result::Ok(ClosureSyncReport {
            closure_objects: total_objs,
            transferred_objects: transferred,
            skipped_present: skipped,
            degraded_offline: false,
        })
    }

    /// Pulls any missing objects in the transitive closure of `roots` from `remote`, verifying
    /// every pulled object's BLAKE3 digest locally before persisting.
    pub fn pull_closure_from_remote(
        &mut self,
        roots: &[ObjectKey],
    ) -> (r: Result<ClosureSyncReport, ServerStoreErr>)
        with Store + StoreSyncTransport + Trace + Alloc + div
        requires roots.len() <= DEFAULT_MAX_CLOSURE_NODES
        ensures match r {
            Result::Ok(_) | Result::Err(_) => true,
        }
    {
        let (endpoint, direction) = match &self.mirror {
            Option::Some(cfg) => (String::from_str(cfg.endpoint.as_str()), cfg.direction),
            Option::None => return Result::Err(ServerStoreErr::MirrorNotConfigured),
        };
        if direction == SyncDirection::PushOnly {
            return Result::Ok(ClosureSyncReport {
                closure_objects: 0u64,
                transferred_objects: 0u64,
                skipped_present: 0u64,
                degraded_offline: false,
            });
        }
        if !StoreSyncTransport::remote_reachable(endpoint.as_str()) {
            self.stats.mirror_offline_fallbacks = self.stats.mirror_offline_fallbacks.saturating_add(1u64);
            return Result::Ok(ClosureSyncReport {
                closure_objects: 0u64,
                transferred_objects: 0u64,
                skipped_present: 0u64,
                degraded_offline: true,
            });
        }

        let mut seen = HashMap::<ObjectKey, bool>::new();
        let mut queue = Vec::<ObjectKey>::with_capacity(roots.len());
        for i in 0usize..roots.len() {
            let rk = roots[i].copy();
            if !seen.contains_key(&rk) {
                let _ = seen.insert(rk.copy(), true);
                queue.push(rk);
            }
        }

        let mut closure_objects: u64 = 0u64;
        let mut transferred: u64 = 0u64;
        let mut skipped: u64 = 0u64;
        let mut head: usize = 0usize;
        while head < queue.len() {
            if closure_objects >= (DEFAULT_MAX_CLOSURE_NODES as u64) {
                return Result::Err(ServerStoreErr::Closure(ClosureError::NodeBudgetExceeded {
                    max_nodes: DEFAULT_MAX_CLOSURE_NODES,
                }));
            }
            let cur = queue[head].copy();
            head += 1usize;
            closure_objects += 1u64;

            let deps_vec = match Store::get(cur.copy()) {
                Result::Ok(Option::Some(obj)) => {
                    skipped += 1u64;
                    self.stats.local_hits = self.stats.local_hits.saturating_add(1u64);
                    obj.deps
                }
                Result::Err(e) => return Result::Err(ServerStoreErr::Local(e)),
                Result::Ok(Option::None) => {
                    let fetched = match StoreSyncTransport::fetch_remote_object(endpoint.as_str(), cur.copy()) {
                        Result::Ok(opt) => opt,
                        Result::Err(MirrorTransportErr::Unreachable)
                        | Result::Err(MirrorTransportErr::TimedOut) => {
                            self.stats.mirror_offline_fallbacks =
                                self.stats.mirror_offline_fallbacks.saturating_add(1u64);
                            return Result::Ok(ClosureSyncReport {
                                closure_objects,
                                transferred_objects: transferred,
                                skipped_present: skipped,
                                degraded_offline: true,
                            });
                        }
                        Result::Err(e) => return Result::Err(ServerStoreErr::Mirror(e)),
                    };
                    let Option::Some((deps, payload)) = fetched else {
                        return Result::Err(ServerStoreErr::Local(StoreError::NotFound(cur)));
                    };
                    let verified = match verify_pulled_object(cur.copy(), deps.as_slice(), payload.as_slice()) {
                        Result::Ok(k) => k,
                        Result::Err(e) => {
                            self.stats.mirror_integrity_rejects =
                                self.stats.mirror_integrity_rejects.saturating_add(1u64);
                            return Result::Err(ServerStoreErr::Mirror(e));
                        }
                    };
                    match Store::put(verified.kind, deps.as_slice(), payload.as_slice()) {
                        Result::Ok(_) => {}
                        Result::Err(e) => return Result::Err(ServerStoreErr::Local(e)),
                    }
                    transferred += 1u64;
                    self.stats.mirror_pulls = self.stats.mirror_pulls.saturating_add(1u64);
                    deps
                }
            };

            for d in 0usize..deps_vec.len() {
                let dk = deps_vec[d].copy();
                if !seen.contains_key(&dk) {
                    let _ = seen.insert(dk.copy(), true);
                    queue.push(dk);
                }
            }
        }

        Trace::label("store_client:pull_closure_from_remote");
        Result::Ok(ClosureSyncReport {
            closure_objects,
            transferred_objects: transferred,
            skipped_present: skipped,
            degraded_offline: false,
        })
    }

    /// Binds a worktree GC root (`"worktree:<worktree_id>"`) protecting the live build head from GC.
    pub fn bind_worktree_root(
        &self,
        root_name: &str,
        head_key: ObjectKey,
    ) -> (r: Result<RootEntry, ServerStoreErr>) with Store + Alloc
        ensures match r {
            Result::Ok(e) => e.target == head_key && e.kind == RootKind::WorktreeHead,
            Result::Err(_) => true,
        }
    {
        let _ = (self, ROOT_PREFIX_WORKTREE);
        if !validate_root_name(root_name) {
            return Result::Err(ServerStoreErr::Local(StoreError::InvalidRoot));
        }
        match bind_root(root_name, RootKind::WorktreeHead, head_key, false) {
            Result::Ok(e) => Result::Ok(e),
            Result::Err(e) => Result::Err(ServerStoreErr::Local(e)),
        }
    }

    /// Persists a `ReceiptRecord` locally and mirrors it to `remote` when push mirroring is enabled.
    pub fn persist_receipt(
        &mut self,
        deps: &[ObjectKey],
        rec: ReceiptRecord,
    ) -> (r: Result<ObjectKey, ServerStoreErr>)
        with Store + StoreSyncTransport + Trace + Alloc + div
        ensures match r {
            Result::Ok(k) => k.kind == ObjectKind::Receipt,
            Result::Err(_) => true,
        }
    {
        let key = match store_receipt(deps, rec) {
            Result::Ok(k) => k,
            Result::Err(e) => return Result::Err(ServerStoreErr::Local(e)),
        };

        let push_endpoint = match &self.mirror {
            Option::Some(cfg) => {
                if cfg.direction == SyncDirection::PushOnly
                    || cfg.direction == SyncDirection::Bidirectional
                {
                    Option::Some(String::from_str(cfg.endpoint.as_str()))
                } else {
                    Option::None
                }
            }
            Option::None => Option::None,
        };

        if let Option::Some(endpoint) = push_endpoint {
            if !StoreSyncTransport::remote_reachable(endpoint.as_str()) {
                self.stats.mirror_offline_fallbacks = self.stats.mirror_offline_fallbacks.saturating_add(1u64);
            } else {
                match Store::get(key.copy()) {
                    Result::Ok(Option::Some(obj)) => {
                        match StoreSyncTransport::push_remote_object(endpoint.as_str(), &obj) {
                            Result::Ok(()) => {
                                self.stats.mirror_pushes = self.stats.mirror_pushes.saturating_add(1u64);
                                Trace::label("store_client:mirror_receipt_push");
                            }
                            Result::Err(MirrorTransportErr::Unreachable)
                            | Result::Err(MirrorTransportErr::TimedOut) => {
                                self.stats.mirror_offline_fallbacks =
                                    self.stats.mirror_offline_fallbacks.saturating_add(1u64);
                            }
                            Result::Err(e) => return Result::Err(ServerStoreErr::Mirror(e)),
                        }
                    }
                    Result::Ok(Option::None) => {}
                    Result::Err(e) => return Result::Err(ServerStoreErr::Local(e)),
                }
            }
        }
        Result::Ok(key)
    }

    /// Looks up a cached `ReceiptRecord` for `receipt_key` and matches it strictly
    /// against `expect`, `expected_merkle_keys`, `expected_decl_count`, and `current_closure_hash`.
    pub fn match_cached_receipt_closed(
        &mut self,
        receipt_key: ObjectKey,
        expect: &GateExpectation,
        expected_merkle_keys: &HashMap<Digest, Digest>,
        expected_decl_count: u64,
        current_closure_hash: &Digest,
    ) -> (r: Result<Result<ReceiptHit, ReceiptMatchMiss>, ServerStoreErr>)
        with Store + Alloc + div
        requires receipt_key.kind == ObjectKind::Receipt
        ensures (expect.gate == GateKind::Release) ==> match r {
            Result::Ok(Result::Err(ReceiptMatchMiss::ReleaseForbidsReceipts)) => true,
            Result::Err(_) => true,
            _ => false,
        }
    {
        let _ = self;
        if expect.gate == GateKind::Release {
            return Result::Ok(Result::Err(ReceiptMatchMiss::ReleaseForbidsReceipts));
        }
        let rec_opt = match lookup_receipt(receipt_key) {
            Result::Ok(o) => o,
            Result::Err(e) => return Result::Err(ServerStoreErr::Typed(e)),
        };
        let Option::Some(rec) = rec_opt else {
            return Result::Err(ServerStoreErr::Local(StoreError::NotFound(receipt_key)));
        };
        Result::Ok(match_receipt_closed(
            &rec,
            expect,
            expected_merkle_keys,
            expected_decl_count,
            current_closure_hash,
        ))
    }

    /// Records a proof failure outcome into `self.failure_index` and `Store`, strictly skipping
    /// non-deterministic wall-clock watchdog kills (`FailureOutcome::WallTimeoutNotCached`).
    pub fn record_failure_outcome(
        &mut self,
        deps: &[ObjectKey],
        outcome: FailureOutcome,
    ) -> (r: Result<Option<ObjectKey>, ServerStoreErr>) with Store + Alloc
        ensures !is_cacheable_failure(&outcome) ==> match r {
            Result::Ok(Option::None) => true,
            _ => false,
        }
        ensures match r {
            Result::Ok(Option::Some(k)) => k.kind == ObjectKind::ProofFailure,
            _ => true,
        }
    {
        match record_failure(&mut self.failure_index, deps, outcome) {
            Result::Ok(opt) => Result::Ok(opt),
            Result::Err(e) => Result::Err(ServerStoreErr::Local(e)),
        }
    }

    /// Queries the deterministic proof-failure cache for `(stmt_hash, tactic_hash, query_budget)`.
    pub fn lookup_cached_failure(
        &self,
        stmt_hash: Digest,
        tactic_hash: Digest,
        query_budget: u64,
        candidate_budgets: &[u64],
    ) -> (r: Result<Option<FailureCacheEntry>, ServerStoreErr>) with Store + Alloc + div
        ensures match r {
            Result::Ok(_) | Result::Err(_) => true,
        }
    {
        let _ = ProofFailureKey {
            stmt_hash: stmt_hash.copy(),
            tactic_hash: tactic_hash.copy(),
            budget_steps: query_budget,
        };
        match lookup_failure_covering_budget(
            &self.failure_index,
            stmt_hash,
            tactic_hash,
            query_budget,
            candidate_budgets,
        ) {
            Result::Ok(opt) => Result::Ok(opt),
            Result::Err(e) => Result::Err(ServerStoreErr::Typed(e)),
        }
    }

    /// Evicts a nightly-refused receipt, its tainted images, downstream receipts, and citing
    /// certificates locally and propagates the eviction list to `remote` when configured.
    pub fn evict_nightly_refusal(
        &mut self,
        refused_key: ObjectKey,
    ) -> (r: Result<EvictionReport, ServerStoreErr>)
        with Store + StoreAdmin + StoreSyncTransport + Trace + Alloc + div
        requires refused_key.kind == ObjectKind::Receipt
        ensures match r {
            Result::Ok(rep) => rep.refused_receipt == refused_key && rep.evicted_receipts.len() >= 1usize,
            Result::Err(_) => true,
        }
    {
        let report = match evict_on_nightly_refusal(refused_key) {
            Result::Ok(rep) => rep,
            Result::Err(e) => return Result::Err(ServerStoreErr::Local(e)),
        };
        if let Option::Some(cfg) = &self.mirror {
            if StoreSyncTransport::remote_reachable(cfg.endpoint.as_str()) {
                let _ = StoreSyncTransport::evict_remote_keys(
                    cfg.endpoint.as_str(),
                    report.evicted_receipts.as_slice(),
                );
                let _ = StoreSyncTransport::evict_remote_keys(
                    cfg.endpoint.as_str(),
                    report.evicted_certificates.as_slice(),
                );
            } else {
                self.stats.mirror_offline_fallbacks = self.stats.mirror_offline_fallbacks.saturating_add(1u64);
            }
        }
        Result::Ok(report)
    }

    /// Runs mark-and-sweep garbage collection on the local store across all persisted roots.
    pub fn collect_garbage_local(
        &self,
        policy: &GcPolicy,
    ) -> (r: Result<GcReport, ServerStoreErr>) with Store + StoreAdmin + Alloc + div
        ensures match r {
            Result::Ok(rep) => rep.dry_run == policy.dry_run,
            Result::Err(_) => true,
        }
    {
        let _ = self;
        match run_gc_all_roots(policy) {
            Result::Ok(rep) => Result::Ok(rep),
            Result::Err(e) => Result::Err(ServerStoreErr::Local(e)),
        }
    }
}

// ---- Mirror & Cache Soundness Laws ------------------------------------------------------------------

/// Release builds NEVER accept any receipt from a remote `remote` mirror.
#[simp]
pub law remote_receipt_never_satisfies_release(cfg: RemoteMirrorConfig, mode: CheckMode)
    ensures !remote_receipt_counts_for_gate(&cfg, mode, GateKind::Release)
    by crush([remote_receipt_counts_for_gate]);

/// Unverified `remote` `x86_64-linux` receipts never count toward `PerCommit` or `Nightly`.
#[simp]
pub law unverified_remote_never_counts_for_gates(cfg: RemoteMirrorConfig, mode: CheckMode)
    requires !cfg.x86_64_pin_gate_verified
    ensures !remote_receipt_counts_for_gate(&cfg, mode, GateKind::PerCommit)
        && !remote_receipt_counts_for_gate(&cfg, mode, GateKind::Nightly)
    by crush([remote_receipt_counts_for_gate]);

/// Resident-server receipts mirrored from `remote` never satisfy `PerCommit` or `Nightly` gates.
#[simp]
pub law remote_resident_receipt_rejected_for_counted_gates(cfg: RemoteMirrorConfig)
    ensures !remote_receipt_counts_for_gate(&cfg, CheckMode::ResidentServer, GateKind::PerCommit)
        && !remote_receipt_counts_for_gate(&cfg, CheckMode::ResidentServer, GateKind::Nightly)
    by crush([remote_receipt_counts_for_gate, receipt_satisfies_gate]);
