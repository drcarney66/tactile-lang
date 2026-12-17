//! Deterministic proof-failure cache keyed by `(stmt, tactic_hash, budget)` (`store/failures.tl`).:
//!
//! - Tactics are deterministic functions of `(goal, env_hash, rule_set_hashes, hints, budget)`,
//!   where `budget` is strictly deterministic `Steps` + `KernelView::enter` steps (never wall clock);
//! - Deterministic failures (`BudgetExhausted`, `NoCertificate`, `SubgoalUnproved`,
//!   `TacticRefused`, `WorkerTrapped`) are stored as `ObjectKind::ProofFailure` records keyed by
//!   `ProofFailureKey { stmt_hash, tactic_hash, budget_steps }` so a search known to fail is not
//!   re-run on every build;
//! - Server watchdog wall-clock kills (`FailureOutcome::WallTimeoutNotCached`) are strictly
//!   excluded from the cache ("timeout (not cached)");
//! - Budget-aware hit logic (`failure_covers_budget`) guarantees that raising `query_budget` above
//!   a cached `BudgetExhausted` failure ALWAYS misses and re-runs the tactic, while re-querying
//!   with `query_budget <= cached_budget` (or re-querying a non-budget failure with
//!   `query_budget >= steps_spent`) hits without re-running.
//!
//! All trait implementations are written by hand without `#[derive]`.

use crate::objects::{Store, StoreError, TypedStoreError, get_typed, put_typed};
use crate::schema::{
    FailureReason, ObjectKey, ObjectKind, ProofFailureKey, ProofFailureRecord, SchemaPayload,
    encode_u64_le_spec, proof_failure_key_digest, proof_failure_key_digest_spec,
};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::Nat;
use lang::int::{u8, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::cmp::View;
use std::spec::map::Map;
use std::tools::blake3::{Digest, Hasher as Blake3Hasher, blake3_spec};
use tactics_api::attrs::simp;

// ---- Domain-separation tag for tactic-identity hashing ----------------------------------------------

/// Domain-separation prefix byte for `compute_tactic_hash` (`TacticIdentity`).
pub const TAG_TACTIC_IDENTITY: u8 = 0x41u8;

// ---- Tactic identity & cacheability classification --------------------------------------------------

/// Complete deterministic identity of a tactic invocation excluding the goal statement and budget.
pub struct TacticIdentity {
    /// Content hash of the worker tactic crate implementing the tactic.
    pub tactic_crate_hash: Digest,
    /// Resolved canonical path of the `#[tactic] fn` (e.g. `"tactics::crush"`, `"tactics::lia"`).
    pub tactic_path: String,
    /// Digest of the kernel `Env` visible to the tactic.
    pub env_hash: Digest,
    /// Sorted digests of all active opted-in rule sets (`#[auto]`, `#[simp]`, `#[ext]`, `#[elim]`).
    pub rule_set_hashes: Vec<Digest>,
    /// Ordered digests of explicit hints and arguments supplied at the `by` site.
    pub hint_hashes: Vec<Digest>,
}

impl Drop for TacticIdentity {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let TacticIdentity {
            tactic_crate_hash: _,
            tactic_path,
            env_hash: _,
            rule_set_hashes,
            hint_hashes,
        } = self;
        let _ = (tactic_path, rule_set_hashes, hint_hashes);
    }
}

/// Outcome of a failed tactic invocation separating cacheable deterministic failures from
/// non-cacheable wall-clock watchdog kills.
pub enum FailureOutcome {
    /// Deterministic failure eligible for persistence under `(stmt_hash, tactic_hash, budget_steps)`.
    Deterministic(ProofFailureRecord),
    /// Non-deterministic server watchdog wall-clock kill: reported as `"timeout (not cached)"`
    /// and strictly forbidden from entering the failure cache.
    WallTimeoutNotCached {
        /// Statement hash of the goal whose worker was killed on wall time.
        stmt_hash: Digest,
        /// Tactic hash of the killed worker invocation.
        tactic_hash: Digest,
        /// Observed wall-clock duration in milliseconds before watchdog termination.
        wall_elapsed_ms: u64,
    },
}

impl Drop for FailureOutcome {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            FailureOutcome::Deterministic(rec) => {
                let _ = rec;
            }
            FailureOutcome::WallTimeoutNotCached {
                stmt_hash: _,
                tactic_hash: _,
                wall_elapsed_ms: _,
            } => {}
        }
    }
}

/// Returns `true` iff `outcome` is deterministic and permitted to be persisted in the failure cache.
///
/// Always returns `false` for `FailureOutcome::WallTimeoutNotCached`.
pub open(pub) fn is_cacheable_failure(outcome: &FailureOutcome) -> (cacheable: bool)
    ensures cacheable <==> match outcome {
        FailureOutcome::Deterministic(_) => true,
        FailureOutcome::WallTimeoutNotCached { .. } => false,
    }
{
    match outcome {
        FailureOutcome::Deterministic(_) => true,
        FailureOutcome::WallTimeoutNotCached { .. } => false,
    }
}

// ---- Budget coverage predicate ----------------------------------------------------------------------

/// Decides whether a cached deterministic failure `rec` conclusively predicts failure for a new
/// query on the same `(stmt_hash, tactic_hash)` with deterministic step budget `query_budget`.
///
/// - Exact match (`query_budget == rec.key.budget_steps`): always covered.
/// - `FailureReason::BudgetExhausted`: covered iff `query_budget <= rec.key.budget_steps`
///   (and `query_budget <= rec.steps_spent`); raising the budget (`query_budget > rec.key.budget_steps`)
///   ALWAYS returns `false` so the prover retries with the larger budget.
/// - Non-budget deterministic termination (`NoCertificate`, `SubgoalUnproved`, `TacticRefused`,
///   `WorkerTrapped`): covered for any `query_budget >= rec.steps_spent` (and exact match), because
///   the deterministic search stopped cleanly before reaching `query_budget`.
pub open(pub) fn failure_covers_budget(rec: &ProofFailureRecord, query_budget: u64) -> (covered: bool)
    ensures (rec.reason == FailureReason::BudgetExhausted && query_budget > rec.key.budget_steps) ==> !covered
    ensures (query_budget == rec.key.budget_steps) ==> covered
{
    if query_budget == rec.key.budget_steps {
        return true;
    }
    match rec.reason {
        FailureReason::BudgetExhausted => {
            query_budget <= rec.key.budget_steps && query_budget <= rec.steps_spent
        }
        FailureReason::NoCertificate
        | FailureReason::SubgoalUnproved
        | FailureReason::TacticRefused
        | FailureReason::WorkerTrapped => query_budget >= rec.steps_spent,
    }
}

// ---- Ghost tactic-hash specification ----------------------------------------------------------------

/// Encodes a sequence of `Digest`s canonically for `tactic_hash_spec`.
pub open(pub) ghost fn encode_digest_seq_spec(ds: Seq<Digest>, idx: Nat) -> Seq<u8>
    requires idx <= ds.len()
    decreases ds.len() - idx
{
    if idx == ds.len() {
        Seq::empty()
    } else {
        ds.index_at(idx).view() ++ encode_digest_seq_spec(ds, idx + 1)
    }
}

/// Canonical domain-separated BLAKE3 digest of a `TacticIdentity`.
pub open(pub) ghost fn tactic_hash_spec(
    tactic_crate_hash: Digest,
    tactic_path: Seq<u8>,
    env_hash: Digest,
    rule_set_hashes: Seq<Digest>,
    hint_hashes: Seq<Digest>,
) -> Digest {
    blake3_spec(
        Seq::singleton(TAG_TACTIC_IDENTITY)
            ++ tactic_crate_hash.view()
            ++ encode_u64_le_spec(tactic_path.len())
            ++ tactic_path
            ++ env_hash.view()
            ++ encode_u64_le_spec(rule_set_hashes.len())
            ++ encode_digest_seq_spec(rule_set_hashes, 0)
            ++ encode_u64_le_spec(hint_hashes.len())
            ++ encode_digest_seq_spec(hint_hashes, 0),
    )
}

/// Computes the canonical `tactic_hash: Digest` for `id`.
pub fn compute_tactic_hash(id: &TacticIdentity) -> (h: Digest)
    ensures h == tactic_hash_spec(
        id.tactic_crate_hash,
        id.tactic_path.view(),
        id.env_hash,
        id.rule_set_hashes.view(),
        id.hint_hashes.view(),
    )
{
    let mut hasher = Blake3Hasher::new();
    hasher.update(&[TAG_TACTIC_IDENTITY]);
    hasher.update(id.tactic_crate_hash.as_bytes().as_slice());
    hasher.update_u64_le(id.tactic_path.len() as u64);
    hasher.update(id.tactic_path.as_bytes());
    hasher.update(id.env_hash.as_bytes().as_slice());
    hasher.update_u64_le(id.rule_set_hashes.len() as u64);
    for i in 0usize..id.rule_set_hashes.len() {
        hasher.update(id.rule_set_hashes[i].as_bytes().as_slice());
    }
    hasher.update_u64_le(id.hint_hashes.len() as u64);
    for j in 0usize..id.hint_hashes.len() {
        hasher.update(id.hint_hashes[j].as_bytes().as_slice());
    }
    hasher.finalize()
}

// ---- Failure cache index & store operations ---------------------------------------------------------

/// Retrieved proof-failure cache entry pairing its store `ObjectKey` with the decoded record.
pub struct FailureCacheEntry {
    /// Content-addressed key of the `ObjectKind::ProofFailure` store object.
    pub object_key: ObjectKey,
    /// Decoded deterministic `ProofFailureRecord`.
    pub record: ProofFailureRecord,
}

impl Drop for FailureCacheEntry {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let FailureCacheEntry { object_key: _, record } = self;
        let _ = record;
    }
}

/// In-memory index mapping `proof_failure_key_digest(key)` to its persisted `ObjectKind::ProofFailure`
/// `ObjectKey` for O(1) failure-cache lookups.
pub struct FailureIndex {
    entries: HashMap<Digest, ObjectKey>,
} invariant {
    forall d: Digest, k: ObjectKey {
        self.entries.view().get(d) == Option::Some(k) ==> k.kind == ObjectKind::ProofFailure
    }
}

impl View for FailureIndex {
    ghost type V = Map<Digest, ObjectKey>;

    ghost fn view(&self) -> Map<Digest, ObjectKey> {
        self.entries.view()
    }
}

impl Drop for FailureIndex {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let FailureIndex { entries } = self;
        let _ = entries;
    }
}

impl FailureIndex {
    /// Creates an empty `FailureIndex` without allocating.
    pub fn new() -> (idx: FailureIndex)
        ensures idx.len() == 0usize && idx.view() == Map::empty()
    {
        FailureIndex { entries: HashMap::new() }
    }

    /// Number of indexed failure keys currently held in `self`.
    pub fn len(&self) -> (n: usize)
        ensures (n as Nat) == self.view().len()
    {
        self.entries.len()
    }

    /// Whether `self` holds zero indexed failure keys.
    pub open(pub) fn is_empty(&self) -> (empty: bool)
        ensures empty <==> (self.len() == 0usize)
    {
        self.len() == 0usize
    }

    /// Looks up the `ObjectKey` indexed for composite `ProofFailureKey` `key`.
    pub fn get_key(&self, key: &ProofFailureKey) -> (r: Option<ObjectKey>)
        ensures match r {
            Option::Some(ok) => self.view().get(proof_failure_key_digest_spec(*key)) == Option::Some(ok),
            Option::None => self.view().get(proof_failure_key_digest_spec(*key)) == Option::None,
        }
    {
        let kd = proof_failure_key_digest(key);
        match self.entries.get(&kd) {
            Option::Some(ok) => Option::Some(ok.copy()),
            Option::None => Option::None,
        }
    }

    /// Registers `object_key` (`ObjectKind::ProofFailure`) under `key` in `self`.
    pub fn register(&mut self, key: ProofFailureKey, object_key: ObjectKey) -> (prev: Option<ObjectKey>) with Alloc
        requires object_key.kind == ObjectKind::ProofFailure
        ensures prev == old(self).view().get(proof_failure_key_digest_spec(key))
        ensures self.view() == old(self).view().insert(proof_failure_key_digest_spec(key), object_key)
        ensures self.get_key(&key) == Option::Some(object_key)
    {
        let kd = proof_failure_key_digest(&key);
        self.entries.insert(kd, object_key)
    }

    /// Removes `key` from `self`, returning its previously indexed `ObjectKey` if present.
    pub fn invalidate(&mut self, key: &ProofFailureKey) -> (prev: Option<ObjectKey>)
        ensures prev == old(self).view().get(proof_failure_key_digest_spec(*key))
        ensures self.view() == old(self).view().remove(proof_failure_key_digest_spec(*key))
        ensures self.get_key(key) == Option::None
    {
        let kd = proof_failure_key_digest(key);
        self.entries.remove(&kd)
    }
}

/// Persists a `FailureOutcome` into the content-addressed store and indexes it in `index`.
///
/// - For `FailureOutcome::WallTimeoutNotCached`: returns `Result::Ok(Option::None)` immediately
///   without writing to `Store` or mutating `index`.
/// - For `FailureOutcome::Deterministic(rec)`: stores `rec` under `ObjectKind::ProofFailure` with
///   `deps`, records its `ObjectKey` in `index` under `rec.key`, and returns `Option::Some(obj_key)`.
pub fn record_failure(
    index: &mut FailureIndex,
    deps: &[ObjectKey],
    outcome: FailureOutcome,
) -> (r: Result<Option<ObjectKey>, StoreError>) with Store + Alloc
    ensures !is_cacheable_failure(&outcome) ==> match r {
        Result::Ok(Option::None) => index.view() == old(index).view(),
        _ => false,
    }
    ensures match r {
        Result::Ok(Option::Some(k)) => k.kind == ObjectKind::ProofFailure,
        _ => true,
    }
{
    match outcome {
        FailureOutcome::WallTimeoutNotCached { .. } => Result::Ok(Option::None),
        FailureOutcome::Deterministic(rec) => {
            let fkey = rec.key.copy();
            let payload = SchemaPayload::ProofFailure(rec);
            let obj_key = put_typed(deps, &payload)?;
            let _ = index.register(fkey, obj_key.copy());
            Result::Ok(Option::Some(obj_key))
        }
    }
}

/// Performs an exact `(stmt_hash, tactic_hash, budget_steps)` failure-cache lookup against `index`
/// and the active `Store`.
pub fn lookup_failure(
    index: &FailureIndex,
    key: &ProofFailureKey,
) -> (r: Result<Option<FailureCacheEntry>, TypedStoreError>) with Store + Alloc + div
    ensures match r {
        Result::Ok(Option::Some(entry)) => entry.object_key.kind == ObjectKind::ProofFailure
            && entry.record.key == *key,
        _ => true,
    }
{
    let Option::Some(obj_key) = index.get_key(key) else {
        return Result::Ok(Option::None);
    };
    match get_typed(obj_key.copy())? {
        Option::Some(SchemaPayload::ProofFailure(rec)) => {
            if rec.key.eq(key) {
                Result::Ok(Option::Some(FailureCacheEntry {
                    object_key: obj_key,
                    record: rec,
                }))
            } else {
                Result::Ok(Option::None)
            }
        }
        _ => Result::Ok(Option::None),
    }
}

/// Checks exact `query_budget` first and then any known `candidate_budgets` for `(stmt_hash, tactic_hash)`,
/// returning the first cached deterministic failure that satisfies `failure_covers_budget`.
///
/// Guarantees that a `BudgetExhausted` entry with `budget_steps < query_budget` is never returned as a hit.
pub fn lookup_failure_covering_budget(
    index: &FailureIndex,
    stmt_hash: Digest,
    tactic_hash: Digest,
    query_budget: u64,
    candidate_budgets: &[u64],
) -> (r: Result<Option<FailureCacheEntry>, TypedStoreError>) with Store + Alloc + div
    ensures match r {
        Result::Ok(Option::Some(entry)) => entry.record.key.stmt_hash == stmt_hash
            && entry.record.key.tactic_hash == tactic_hash
            && failure_covers_budget(&entry.record, query_budget),
        _ => true,
    }
{
    let exact_key = ProofFailureKey {
        stmt_hash: stmt_hash.copy(),
        tactic_hash: tactic_hash.copy(),
        budget_steps: query_budget,
    };
    if let Option::Some(hit) = lookup_failure(index, &exact_key)? {
        return Result::Ok(Option::Some(hit));
    }
    for i in 0usize..candidate_budgets.len() {
        let cand_key = ProofFailureKey {
            stmt_hash: stmt_hash.copy(),
            tactic_hash: tactic_hash.copy(),
            budget_steps: candidate_budgets[i],
        };
        if let Option::Some(hit) = lookup_failure(index, &cand_key)? {
            if failure_covers_budget(&hit.record, query_budget) {
                return Result::Ok(Option::Some(hit));
            }
        }
    }
    Result::Ok(Option::None)
}

/// Removes all indexed failure entries in `keys` matching `stmt_hash`, returning how many were removed.
pub fn invalidate_stmt_failures(
    index: &mut FailureIndex,
    stmt_hash: Digest,
    keys: &[ProofFailureKey],
) -> (removed: usize)
    ensures removed <= keys.len()
{
    let mut count: usize = 0usize;
    for i in 0usize..keys.len()
        invariant count <= i
    {
        if keys[i].stmt_hash.eq(&stmt_hash) {
            if index.invalidate(&keys[i]).is_some() {
                count += 1usize;
            }
        }
    }
    count
}

// ---- Determinism & cacheability laws ----------------------------------------------------------------

/// Wall-clock watchdog kills are NEVER cacheable.
#[simp]
pub law wall_timeout_never_cacheable(stmt_hash: Digest, tactic_hash: Digest, wall_elapsed_ms: u64)
    ensures !is_cacheable_failure(&FailureOutcome::WallTimeoutNotCached {
        stmt_hash,
        tactic_hash,
        wall_elapsed_ms,
    })
    by crush([is_cacheable_failure]);

/// Raising `query_budget` strictly above a cached `BudgetExhausted` failure ALWAYS misses.
#[simp]
pub law higher_budget_retries_budget_exhausted(rec: ProofFailureRecord, query_budget: u64)
    requires rec.reason == FailureReason::BudgetExhausted && query_budget > rec.key.budget_steps
    ensures !failure_covers_budget(&rec, query_budget)
    by crush([failure_covers_budget]);

/// Any cached failure always covers its own exact recorded budget.
#[simp]
pub law exact_budget_always_covered(rec: ProofFailureRecord)
    ensures failure_covers_budget(&rec, rec.key.budget_steps)
    by crush([failure_covers_budget]);

/// A `BudgetExhausted` failure at `budget_steps` covers every smaller `query_budget <= steps_spent`.
pub law smaller_budget_covered_by_budget_exhausted(rec: ProofFailureRecord, query_budget: u64)
    requires rec.reason == FailureReason::BudgetExhausted
    requires query_budget <= rec.key.budget_steps && query_budget <= rec.steps_spent
    ensures failure_covers_budget(&rec, query_budget)
    by crush([failure_covers_budget]);

/// `tactic_hash_spec` is purely deterministic over `(tactic_crate_hash, tactic_path, env_hash, rule_sets, hints)`.
pub law tactic_hash_deterministic(
    c1: Digest,
    c2: Digest,
    p1: Seq<u8>,
    p2: Seq<u8>,
    e1: Digest,
    e2: Digest,
    r1: Seq<Digest>,
    r2: Seq<Digest>,
    h1: Seq<Digest>,
    h2: Seq<Digest>,
)
    requires c1 == c2 && p1 == p2 && e1 == e2 && r1 == r2 && h1 == h2
    ensures tactic_hash_spec(c1, p1, e1, r1, h1) == tactic_hash_spec(c2, p2, e2, r2, h2)
    by crush([tactic_hash_spec]);
