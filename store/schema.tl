//! Canonical schema and wire serialization for all 12 content-addressed store object kinds
//! (`store/schema.tl`).
//!
//! Defines the typed payload records, canonical domain-separated encodings, and content-addressed
//! key derivations for all twelve object kinds:
//! 1. `SourceUnit` — `.tl` source bytes with item-comptime output and expander dependency digests;
//! 2. `Interface` — split into `ModelInterfaceRecord` (signature, contracts, effect row, model
//!    type) and `MachineInterfaceRecord` (footprint, calling convention, layout, contract hash) so
//!    changing machine layout never re-keys model proofs and editing a closed body that preserves
//!    both interfaces re-keys no other function;
//! 3. `Core0Scc` — one recursive Core₀ SCC keyed by implementation hash, callees by 64-bit symbol
//!    digest (`FunId`), internal refs by dense SCC index, recording `open` callees in scope;
//! 4. `FunArena` — one function in one dialect (`ir::FunArena<D>`, keyed by `FunHash`);
//! 5. `Witness` — one checker's witness for one function (`WitnessHash`);
//! 6. `Declaration` — exported kernel declaration keyed by canonical `DeclHash` (`term/merkle`),
//!    separating display-only binder side tables from the hashed DAG and recording explicit
//!    `f::body` dependencies on body-dependent law units;
//! 7. `ProofSuccess` — keyed by statement hash (validity never depends on who found the proof),
//!    carrying the proof DAG, closure hash, checker-logged read set and fired
//!    name-keyed rules, structured axiom footprint, and checker key;
//! 8. `ProofFailure` — keyed by deterministic `(statement, tactic_hash, budget_steps)` (never wall
//!    clock);
//! 9. `Certificate` — keyed by `CertKeyData` (`fa`, `fb`, `w`, callee machine interfaces, inlined
//!    callee impl hashes for `inst` only, cited rule hashes, checker declaration key),
//!    holding the checked statement digest and its `Receipt` object key;
//! 10. `ObjectFile` — compiled object file (`ObjHash`) with symbol table and relocations;
//! 11. `Image` — linked executable or library (`ImageHash`) with its `ProgCertRecord`;
//! 12. `Receipt` — checker verification receipt keyed by `(unit_key, checker_identity)` carrying
//!     the full `kernel::receipts::Receipt` and unit closure hash.
//!
//! All trait implementations are written by hand without `#[derive]`.

use export::prelude::{NameComponent, StructuredName};
use kernel::receipts::{
    CheckMode, DeclReceipt, FiredRule, LookupKind, ReadOutcome, ReadSetEntry, Receipt,
    ReceiptDeclKind, ReceiptHeader, ReceiptParseErr, ReceiptVerdict, SupervisedExitClass,
};
use lang::array::splat;
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::Nat;
use lang::int::{i64, u8, u32, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::hash::{Hash, Hasher};
use std::tools::blake3::{Digest, Hasher as Blake3Hasher, blake3_spec};
pub use std::tools::store::{
    ObjectKey, ObjectKind, STORE_FORMAT_VERSION, compute_object_key, encode_object_envelope,
    encode_u64_le_spec, object_digest_spec,
};
use tactics_api::attrs::simp;
use tcb::checker::supervisor::CheckerKind;
use tcb::spec::prims::{Digest256, WELL_KNOWN_COUNT, WellKnown, digest256_eq, well_known_at};

// ---- Canonical schema wire-format constants ---------------------------------------------------------

/// Four-byte magic prefix identifying canonical Tactile typed store payloads (`"TLS2"`).
pub const SCHEMA_MAGIC: [u8; 4] = [0x54u8, 0x4cu8, 0x53u8, 0x32u8];

/// Canonical binary schema encoding version (`1`).
pub const SCHEMA_VERSION: u32 = 1u32;

/// Domain-separation byte distinguishing `InterfaceKind::Model` payloads from machine interfaces.
pub const TAG_IFACE_MODEL: u8 = 0x01u8;

/// Domain-separation byte distinguishing `InterfaceKind::Machine` payloads from model interfaces.
pub const TAG_IFACE_MACHINE: u8 = 0x02u8;

/// Domain-separation prefix for certificate key hashing (`CertKeyData`).
pub const TAG_CERT_KEY: u8 = 0x21u8;

/// Domain-separation prefix for deterministic proof-failure cache key hashing.
pub const TAG_FAILURE_KEY: u8 = 0x22u8;

/// Domain-separation prefix for receipt cache key hashing `(unit_key, checker_identity)`.
pub const TAG_RECEIPT_KEY: u8 = 0x23u8;

// ---- Schema decoding error --------------------------------------------------------------------------

/// Error returned while decoding a typed `SchemaPayload` from canonical store bytes.
pub enum SchemaError {
    /// Payload ended before a required field or length-prefixed slice completed.
    Truncated,
    /// Leading 4-byte magic did not match `SCHEMA_MAGIC` (`"TLS2"`).
    BadMagic,
    /// Schema version word did not match `SCHEMA_VERSION`.
    UnsupportedVersion(u32),
    /// Unrecognized object kind or sub-variant tag byte.
    UnknownTag(u8),
    /// Decoded object kind disagreed with the expected `ObjectKind`.
    KindMismatch {
        /// Object kind expected by the caller or `ObjectKey`.
        expected: ObjectKind,
        /// Object kind tag found inside the payload header.
        found: ObjectKind,
    },
    /// Embedded string field was not valid RFC 3629 UTF-8.
    InvalidUtf8,
    /// Embedded checker receipt NDJSON failed `kernel::receipts::parse_receipt_ndjson`.
    InvalidReceipt(ReceiptParseErr),
    /// Extra unconsumed trailing bytes remained after decoding the payload.
    TrailingBytes,
}

// ---- 1. SourceUnit (`ObjectKind::SourceUnit`, tag 1) ------------------------------------------------

/// Store payload for a `.tl` source unit and the item-comptime output it produced.
pub struct SourceUnitRecord {
    /// Canonical workspace-relative path of the `.tl` source file.
    pub unit_path: String,
    /// Exact UTF-8 bytes of the `.tl` source file.
    pub source_bytes: Vec<u8>,
    /// Deterministic serialized output emitted by item-comptime expanders on this unit.
    pub comptime_items: Vec<u8>,
    /// Digests of all expander crates and inputs read during item-comptime expansion.
    pub comptime_deps: Vec<Digest>,
}

impl Drop for SourceUnitRecord {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let SourceUnitRecord { unit_path, source_bytes, comptime_items, comptime_deps } = self;
        let _ = (unit_path, source_bytes, comptime_items, comptime_deps);
    }
}

// ---- 2. Interface — Model vs Machine split (`ObjectKind::Interface`, tag 2) -------------------------

/// Distinguishes the two sealed interfaces of a function or type.
pub enum InterfaceKind {
    /// Model interface: signature, contracts, written effect row, and model type (`f.gen`, laws, obs).
    Model,
    /// Machine interface: footprint, calling convention, stack bound, and layout (certificates only).
    Machine,
}

impl Copy for InterfaceKind {
    open(pub) fn copy(&self) -> (r: InterfaceKind)
        ensures r == *self
    {
        match self {
            InterfaceKind::Model => InterfaceKind::Model,
            InterfaceKind::Machine => InterfaceKind::Machine,
        }
    }
}

impl Clone for InterfaceKind {
    open(pub) fn clone(&self) -> (c: InterfaceKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for InterfaceKind {
    open(pub) fn eq(&self, other: &InterfaceKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (InterfaceKind::Model, InterfaceKind::Model)
            | (InterfaceKind::Machine, InterfaceKind::Machine) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([InterfaceKind::eq]);
}

impl InterfaceKind {
    /// Canonical domain-separation byte (`TAG_IFACE_MODEL` vs `TAG_IFACE_MACHINE`).
    pub open(pub) fn tag_byte(&self) -> (t: u8)
        ensures t == TAG_IFACE_MODEL || t == TAG_IFACE_MACHINE
    {
        match self {
            InterfaceKind::Model => TAG_IFACE_MODEL,
            InterfaceKind::Machine => TAG_IFACE_MACHINE,
        }
    }
}

/// Sealed model interface of a function or type.
///
/// Serves `f.gen`, obligations, and laws. Editing a closed body that preserves this interface
/// re-keys no caller's model, obligations, or non-`f::body` laws.
pub struct ModelInterfaceRecord {
    /// Stable 64-bit symbol digest matching `pcb::dialect::FunId`.
    pub fun_id: u64,
    /// Digest of the canonical type signature (type params, param types, return type).
    pub signature_hash: Digest,
    /// Digest of all contract clauses (`requires`, `ensures`, `ok_if`, `exits`, `decreases`).
    pub contracts_hash: Digest,
    /// Digest of the complete module-boundary effect row.
    pub effect_row_hash: Digest,
    /// Digest of the translated `f.gen` model type.
    pub model_type_hash: Digest,
    /// Whether this item is `open` / `open(crate)` / `open(pub)` (dependents inside scope bind impl).
    pub is_open_in_scope: bool,
    /// Canonical serialized model interface payload.
    pub payload: Vec<u8>,
}

impl Drop for ModelInterfaceRecord {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ModelInterfaceRecord {
            fun_id: _,
            signature_hash: _,
            contracts_hash: _,
            effect_row_hash: _,
            model_type_hash: _,
            is_open_in_scope: _,
            payload,
        } = self;
        let _ = payload;
    }
}

/// Sealed machine interface of a function or type (`MachIface`).
///
/// Serves backend certificates only; changes here never invalidate model proofs or laws.
pub struct MachineInterfaceRecord {
    /// Stable 64-bit symbol digest matching `pcb::dialect::FunId`.
    pub fun_id: u64,
    /// Digest of callee-saved registers, memory footprint, and static stack bound (`NatInf`).
    pub footprint_hash: Digest,
    /// Digest of argument/result calling-convention locations under `Isa::conv`.
    pub conv_hash: Digest,
    /// Digest of `LayoutTable` and `Repr` entries referenced by the signature.
    pub layout_hash: Digest,
    /// Digest tying the machine interface back to the function's contract.
    pub contract_hash: Digest,
    /// Canonical serialized `MachIface` payload.
    pub payload: Vec<u8>,
}

impl Drop for MachineInterfaceRecord {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let MachineInterfaceRecord {
            fun_id: _,
            footprint_hash: _,
            conv_hash: _,
            layout_hash: _,
            contract_hash: _,
            payload,
        } = self;
        let _ = payload;
    }
}

/// Unified `ObjectKind::Interface` record covering the model / machine interface split.
pub enum InterfaceRecord {
    /// Model interface (serves `f.gen`, obligations, and laws).
    Model(ModelInterfaceRecord),
    /// Machine interface (serves backend certificates only).
    Machine(MachineInterfaceRecord),
}

impl Drop for InterfaceRecord {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            InterfaceRecord::Model(m) => {
                let _ = m;
            }
            InterfaceRecord::Machine(m) => {
                let _ = m;
            }
        }
    }
}

impl InterfaceRecord {
    /// Returns whether this interface record is `InterfaceKind::Model` or `InterfaceKind::Machine`.
    pub open(pub) fn kind(&self) -> (k: InterfaceKind)
        ensures match self {
            InterfaceRecord::Model(_) => k == InterfaceKind::Model,
            InterfaceRecord::Machine(_) => k == InterfaceKind::Machine,
        }
    {
        match self {
            InterfaceRecord::Model(_) => InterfaceKind::Model,
            InterfaceRecord::Machine(_) => InterfaceKind::Machine,
        }
    }

    /// Returns the 64-bit symbol digest (`FunId`) of the function or type described by `self`.
    pub open(pub) fn fun_id(&self) -> (id: u64)
        ensures match self {
            InterfaceRecord::Model(m) => id == m.fun_id,
            InterfaceRecord::Machine(m) => id == m.fun_id,
        }
    {
        match self {
            InterfaceRecord::Model(m) => m.fun_id,
            InterfaceRecord::Machine(m) => m.fun_id,
        }
    }
}

// ---- 3. Core0Scc (`ObjectKind::CoreScc`, tag 3) -----------------------------------------------------

/// Reference to an `open` callee inside its open scope whose implementation hash enters an SCC key.
pub struct OpenCalleeRef {
    /// Stable 64-bit symbol digest of the `open` callee.
    pub callee_fun_id: u64,
    /// Implementation hash (`Core0Scc` digest) of that `open` callee.
    pub impl_hash: Digest,
}

impl Copy for OpenCalleeRef {
    open(pub) fn copy(&self) -> (r: OpenCalleeRef)
        ensures r == *self
    {
        OpenCalleeRef {
            callee_fun_id: self.callee_fun_id,
            impl_hash: self.impl_hash.copy(),
        }
    }
}

impl Clone for OpenCalleeRef {
    open(pub) fn clone(&self) -> (c: OpenCalleeRef)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for OpenCalleeRef {
    open(pub) fn eq(&self, other: &OpenCalleeRef) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.callee_fun_id == other.callee_fun_id && self.impl_hash.eq(&other.impl_hash)
    }
    law eq_spec(a, b) by crush([OpenCalleeRef::eq, Digest::eq_spec]);
}

/// One recursive Core₀ strongly connected component keyed by implementation hash.
///
/// External callees are named by 64-bit symbol digest (`FunId`); mutually recursive internal
/// references use dense SCC member indices (Unison-style).
pub struct Core0SccRecord {
    /// Ordered 64-bit symbol digests of all functions belonging to this recursive SCC.
    pub member_fun_ids: Vec<u64>,
    /// Sealed model interface hashes `(callee_fun_id, model_iface_digest)` abstracted by this SCC.
    pub model_iface_deps: Vec<(u64, Digest)>,
    /// Implementation hashes of `open` callees in scope (empty when all callees are closed).
    pub open_callee_deps: Vec<OpenCalleeRef>,
    /// Canonical serialized Core₀ SCC representation.
    pub core0_bytes: Vec<u8>,
}

impl Drop for Core0SccRecord {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let Core0SccRecord {
            member_fun_ids,
            model_iface_deps,
            open_callee_deps,
            core0_bytes,
        } = self;
        let _ = (member_fun_ids, model_iface_deps, open_callee_deps, core0_bytes);
    }
}

// ---- 4. FunArena (`ObjectKind::FunArena`, tag 4) ----------------------------------------------------

/// One function in one compiler/machine dialect (`ir::FunArena<D>`, keyed by `FunHash`).
pub struct FunArenaRecord {
    /// Stable 64-bit symbol digest of the monomorphized/lowered function.
    pub fun_id: u64,
    /// Canonical dialect tag (e.g. `"core.mono"`, `"mir"`, `"a64.sel"`, `"a64.phys"`, `"x64.phys"`).
    pub dialect_tag: String,
    /// Implementation hash of the originating `Core0Scc` (or prior dialect stage).
    pub source_scc_hash: Digest,
    /// Canonical quoted `ir::FunArena<D>` bytes.
    pub arena_bytes: Vec<u8>,
}

impl Drop for FunArenaRecord {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let FunArenaRecord { fun_id: _, dialect_tag, source_scc_hash: _, arena_bytes } = self;
        let _ = (dialect_tag, arena_bytes);
    }
}

// ---- 5. Witness (`ObjectKind::Witness`, tag 5) ------------------------------------------------------

/// One checker's witness for one function (`WitnessHash`).
pub struct WitnessRecord {
    /// Stable 64-bit symbol digest of the function being certified.
    pub fun_id: u64,
    /// Canonical `DeclHash` of the kernel checker (`Sim`, `inst`, `layout`, `link`, `data`).
    pub checker_decl_key: Digest,
    /// `FunHash` of the source-dialect function arena.
    pub src_fun_hash: Digest,
    /// `FunHash` of the target-dialect function arena.
    pub dst_fun_hash: Digest,
    /// Canonical quoted witness payload (e.g. `SimWitness`, `InstWitness`, `LayoutWitness`).
    pub witness_bytes: Vec<u8>,
}

impl Drop for WitnessRecord {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let WitnessRecord {
            fun_id: _,
            checker_decl_key: _,
            src_fun_hash: _,
            dst_fun_hash: _,
            witness_bytes,
        } = self;
        let _ = witness_bytes;
    }
}

// ---- 6. Declaration (`ObjectKind::Declaration`, tag 6) ----------------------------------------------

/// Role played by an exported kernel declaration stored under `ObjectKind::Declaration`.
pub enum DeclRole {
    /// Generic model `f.gen` parameterized over sealed callee contracts.
    ModelGen,
    /// One-line instantiation `f := f.gen(..)` binding concrete callees.
    ModelInst,
    /// Proof obligation emitted from `f`'s contract, loop invariants, or `NoTrap` site.
    Obligation,
    /// User-declared or generated `law`.
    Law,
    /// Certificate refinement or layout/link statement.
    CertStmt,
    /// Auxiliary ghost type, definition, or structural theory declaration.
    AuxDef,
}

impl Copy for DeclRole {
    open(pub) fn copy(&self) -> (r: DeclRole)
        ensures r == *self
    {
        match self {
            DeclRole::ModelGen => DeclRole::ModelGen,
            DeclRole::ModelInst => DeclRole::ModelInst,
            DeclRole::Obligation => DeclRole::Obligation,
            DeclRole::Law => DeclRole::Law,
            DeclRole::CertStmt => DeclRole::CertStmt,
            DeclRole::AuxDef => DeclRole::AuxDef,
        }
    }
}

impl Clone for DeclRole {
    open(pub) fn clone(&self) -> (c: DeclRole)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for DeclRole {
    open(pub) fn eq(&self, other: &DeclRole) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.tag_byte() == other.tag_byte()
    }
    law eq_spec(a, b) by crush([DeclRole::eq, DeclRole::tag_byte]);
}

impl DeclRole {
    /// Canonical single-byte discriminant (`1..=6`).
    pub open(pub) fn tag_byte(&self) -> (t: u8)
        ensures 1u8 <= t && t <= 6u8
    {
        match self {
            DeclRole::ModelGen => 1u8,
            DeclRole::ModelInst => 2u8,
            DeclRole::Obligation => 3u8,
            DeclRole::Law => 4u8,
            DeclRole::CertStmt => 5u8,
            DeclRole::AuxDef => 6u8,
        }
    }
}

/// Explicit `f::body` dependency recorded on a body-dependent law unit.
pub struct BodyDepRef {
    /// Stable 64-bit symbol digest of the closed function cited as `f::body`.
    pub callee_fun_id: u64,
    /// Implementation hash (`Core0Scc` digest) of `f` recorded so body edits re-key this law.
    pub impl_hash: Digest,
}

impl Copy for BodyDepRef {
    open(pub) fn copy(&self) -> (r: BodyDepRef)
        ensures r == *self
    {
        BodyDepRef {
            callee_fun_id: self.callee_fun_id,
            impl_hash: self.impl_hash.copy(),
        }
    }
}

impl Clone for BodyDepRef {
    open(pub) fn clone(&self) -> (c: BodyDepRef)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for BodyDepRef {
    open(pub) fn eq(&self, other: &BodyDepRef) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.callee_fun_id == other.callee_fun_id && self.impl_hash.eq(&other.impl_hash)
    }
    law eq_spec(a, b) by crush([BodyDepRef::eq, Digest::eq_spec]);
}

/// Exported kernel declaration stored under `ObjectKind::Declaration` (`DeclHash`).
///
/// The binder display side table is stored alongside the hash-consed de Bruijn DAG for diagnostics
/// and delaboration, while `decl_key` is computed strictly over the binder-name-free Merkle DAG.
pub struct DeclarationRecord {
    /// Structured hierarchical Lean kernel name of this declaration.
    pub name: StructuredName,
    /// Logical role of this declaration in the Tactile pipeline.
    pub role: DeclRole,
    /// Canonical `DeclHash` computed by `term/merkle` (compared with `learn-lean`'s key).
    pub decl_key: Digest,
    /// Hash-consed binary term DAG bytes with de Bruijn indices and `let` sharing preserved.
    pub term_dag_bytes: Vec<u8>,
    /// Display-only binder-name side table excluded from `decl_key`.
    pub binder_side_table: Vec<u8>,
    /// Explicit `f::body` implementation dependencies (non-empty only on body-dependent law units).
    pub body_deps: Vec<BodyDepRef>,
}

impl Drop for DeclarationRecord {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let DeclarationRecord {
            name,
            role: _,
            decl_key: _,
            term_dag_bytes,
            binder_side_table,
            body_deps,
        } = self;
        let _ = (name, term_dag_bytes, binder_side_table, body_deps);
    }
}

// ---- 7. ProofSuccess (`ObjectKind::ProofSuccess`, tag 7) --------------------------------------------

/// Cached proof success keyed strictly by statement hash.
///
/// Validity never depends on which tactic produced the proof term: checks `closure_hash`
/// and checks `read_set` (misses included) plus `fired_rules` against pins.
pub struct ProofSuccessRecord {
    /// Canonical Merkle statement hash (`term/merkle::stmt_key`).
    pub stmt_hash: Digest,
    /// Hash-consed proof term DAG bytes.
    pub term_dag_bytes: Vec<u8>,
    /// Transitive unit closure hash under which the proof was checked.
    pub closure_hash: Digest,
    /// Checker-logged read set (every looked-up constant type/value/inductive + misses).
    pub read_set: Vec<ReadSetEntry>,
    /// Checker-logged name-keyed reduction rules fired during typechecking.
    pub fired_rules: Vec<FiredRule>,
    /// Structured-name axiom footprint verified to lie inside `{["propext"], ["Quot", "sound"]}`.
    pub axiom_footprint: Vec<StructuredName>,
    /// declaration key computed by the checker that admitted this proof.
    pub checker_key: Digest,
}

impl Drop for ProofSuccessRecord {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ProofSuccessRecord {
            stmt_hash: _,
            term_dag_bytes,
            closure_hash: _,
            read_set,
            fired_rules,
            axiom_footprint,
            checker_key: _,
        } = self;
        let _ = (term_dag_bytes, read_set, fired_rules, axiom_footprint);
    }
}

// ---- 8. ProofFailure (`ObjectKind::ProofFailure`, tag 8) --------------------------------------------

/// Deterministic cache key for proof failures: `(stmt_hash, tactic_hash, budget_steps)`.
///
/// Budgets are deterministic `Steps` + `KernelView` steps, never wall-clock time.
pub struct ProofFailureKey {
    /// Canonical Merkle statement hash of the unproved goal.
    pub stmt_hash: Digest,
    /// Canonical BLAKE3 hash of the tactic crate, tactic path, env hash, rule sets, and hints.
    pub tactic_hash: Digest,
    /// Deterministic step budget (`Steps` + `KernelView::enter` steps).
    pub budget_steps: u64,
}

impl Copy for ProofFailureKey {
    open(pub) fn copy(&self) -> (r: ProofFailureKey)
        ensures r == *self
    {
        ProofFailureKey {
            stmt_hash: self.stmt_hash.copy(),
            tactic_hash: self.tactic_hash.copy(),
            budget_steps: self.budget_steps,
        }
    }
}

impl Clone for ProofFailureKey {
    open(pub) fn clone(&self) -> (c: ProofFailureKey)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for ProofFailureKey {
    open(pub) fn eq(&self, other: &ProofFailureKey) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.stmt_hash.eq(&other.stmt_hash)
            && self.tactic_hash.eq(&other.tactic_hash)
            && self.budget_steps == other.budget_steps
    }
    law eq_spec(a, b) by crush([ProofFailureKey::eq, Digest::eq_spec]);
}

impl Ord for ProofFailureKey {
    open(pub) fn cmp(&self, other: &ProofFailureKey) -> (ord: Ordering)
        ensures ord == self.stmt_hash.cmp(&other.stmt_hash)
            .then(self.tactic_hash.cmp(&other.tactic_hash))
            .then(self.budget_steps.cmp(&other.budget_steps))
    {
        self.stmt_hash
            .cmp(&other.stmt_hash)
            .then(self.tactic_hash.cmp(&other.tactic_hash))
            .then(self.budget_steps.cmp(&other.budget_steps))
    }
    law cmp_eq(a, b) by crush([ProofFailureKey::cmp, Digest::cmp_eq, Ordering::then]);
    law cmp_antisym(a, b) by crush([ProofFailureKey::cmp, Digest::cmp_antisym, Ordering::then, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([ProofFailureKey::cmp, Digest::cmp_trans, Ordering::then]);
}

impl Hash for ProofFailureKey {
    fn hash<H: Hasher>(&self, state: H) -> H {
        let s1 = self.stmt_hash.hash(state);
        let s2 = self.tactic_hash.hash(s1);
        s2.write_u64(self.budget_steps)
    }
}

/// Deterministic failure reason stored inside a `ProofFailureRecord` (excludes wall timeouts).
pub enum FailureReason {
    /// Tactic exhausted its deterministic `Steps` / `KernelView` step budget (`TacFail::Budget`).
    BudgetExhausted,
    /// Reflective decision procedure found no certificate (`TacFail::NoCertificate`).
    NoCertificate,
    /// Tactic split the goal and at least one subgoal remained unproved.
    SubgoalUnproved,
    /// Tactic explicitly refused the goal with a diagnostic.
    TacticRefused,
    /// Worker process aborted via a deterministic trap (never a non-deterministic wall timeout).
    WorkerTrapped,
}

impl Copy for FailureReason {
    open(pub) fn copy(&self) -> (r: FailureReason)
        ensures r == *self
    {
        match self {
            FailureReason::BudgetExhausted => FailureReason::BudgetExhausted,
            FailureReason::NoCertificate => FailureReason::NoCertificate,
            FailureReason::SubgoalUnproved => FailureReason::SubgoalUnproved,
            FailureReason::TacticRefused => FailureReason::TacticRefused,
            FailureReason::WorkerTrapped => FailureReason::WorkerTrapped,
        }
    }
}

impl Clone for FailureReason {
    open(pub) fn clone(&self) -> (c: FailureReason)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for FailureReason {
    open(pub) fn eq(&self, other: &FailureReason) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.tag_byte() == other.tag_byte()
    }
    law eq_spec(a, b) by crush([FailureReason::eq, FailureReason::tag_byte]);
}

impl FailureReason {
    /// Canonical single-byte discriminant (`1..=5`).
    pub open(pub) fn tag_byte(&self) -> (t: u8)
        ensures 1u8 <= t && t <= 5u8
    {
        match self {
            FailureReason::BudgetExhausted => 1u8,
            FailureReason::NoCertificate => 2u8,
            FailureReason::SubgoalUnproved => 3u8,
            FailureReason::TacticRefused => 4u8,
            FailureReason::WorkerTrapped => 5u8,
        }
    }
}

/// Cached deterministic proof failure record (`ObjectKind::ProofFailure`).
pub struct ProofFailureRecord {
    /// Composite cache key `(stmt_hash, tactic_hash, budget_steps)`.
    pub key: ProofFailureKey,
    /// Deterministic failure classification.
    pub reason: FailureReason,
    /// Deterministic steps spent before stopping (`<= key.budget_steps`).
    pub steps_spent: u64,
    /// Deterministic rendered diagnostic summary for reporting without re-running the tactic.
    pub summary: String,
    /// Optional statement hash of the subgoal where the tactic stopped.
    pub failed_subgoal_stmt: Option<Digest>,
}

impl Drop for ProofFailureRecord {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ProofFailureRecord {
            key: _,
            reason: _,
            steps_spent: _,
            summary,
            failed_subgoal_stmt: _,
        } = self;
        let _ = summary;
    }
}

// ---- 9. Certificate (`ObjectKind::Certificate`, tag 9) ----------------------------------------------

/// Content-addressed certificate key wire record (`door::CertKey`).
///
/// Serialized store counterpart of `door::types::CertKey`, recording: source `FunHash`, target
/// `FunHash`, `WitnessHash`, callee machine-interface hashes, inlined callee implementation hashes
/// (populated by `inst` only, empty for other passes), cited rule `DeclHash`es, and the checker's
/// `DeclHash`. Editing an unrelated function or adding an unrelated rule changes zero bytes of this
/// key.
pub struct CertKeyData {
    /// Source-dialect function arena digest (`FunHash`).
    pub fa: Digest,
    /// Target-dialect function arena digest (`FunHash`).
    pub fb: Digest,
    /// Checker witness digest (`WitnessHash`).
    pub w: Digest,
    /// Sorted `(callee_fun_id, machine_iface_hash)` pairs for callees invoked by this function.
    pub callees: Vec<(u64, Digest)>,
    /// Sorted `(callee_fun_id, impl_hash)` pairs for callees inlined by `inst` (empty otherwise).
    pub inlined_callees: Vec<(u64, Digest)>,
    /// Sorted `DeclHash`es of the rules actually cited by the walk (`Cites::rules`).
    pub rules: Vec<Digest>,
    /// Canonical `DeclHash` of the checker (`Sim`, `inst`, `layout`, `link`, `data`).
    pub checker: Digest,
}

impl Drop for CertKeyData {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CertKeyData { fa: _, fb: _, w: _, callees, inlined_callees, rules, checker: _ } = self;
        let _ = (callees, inlined_callees, rules);
    }
}

/// Checked function certificate record stored under `ObjectKind::Certificate`.
pub struct CertificateRecord {
    /// Minimal certificate key.
    pub cert_key: CertKeyData,
    /// Canonical digest of the checked refinement / layout theorem statement.
    pub stmt_digest: Digest,
    /// Store key of the `ObjectKind::Receipt` certifying this theorem (`receipt_key.kind == Receipt`).
    pub receipt_key: ObjectKey,
}

impl Drop for CertificateRecord {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CertificateRecord { cert_key, stmt_digest: _, receipt_key: _ } = self;
        let _ = cert_key;
    }
}

// ---- 10. ObjectFile (`ObjectKind::ObjectFile`, tag 10) ----------------------------------------------

/// One symbol entry inside a compiled object file (`tcb/spec/obj`).
pub struct ObjSymbol {
    /// Dense object symbol table index matching `tcb/spec/obj::SymId`.
    pub sym_id: u32,
    /// Stable 64-bit function symbol digest (`FunId`).
    pub fun_id: u64,
    /// Linker symbol name.
    pub name: String,
    /// Byte offset inside the object code/data section.
    pub offset: u64,
    /// Byte length of the emitted symbol body.
    pub size: u64,
}

impl Drop for ObjSymbol {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ObjSymbol { sym_id: _, fun_id: _, name, offset: _, size: _ } = self;
        let _ = name;
    }
}

/// One relocation record inside a compiled object file.
pub struct ObjReloc {
    /// Byte offset of the relocation site inside the section.
    pub offset: u64,
    /// Target symbol table index (`SymId`).
    pub sym_id: u32,
    /// Architecture-specific ELF/Mach-O relocation type code.
    pub reloc_kind: u32,
    /// Signed relocation addend.
    pub addend: i64,
}

impl Copy for ObjReloc {
    open(pub) fn copy(&self) -> (r: ObjReloc)
        ensures r == *self
    {
        ObjReloc {
            offset: self.offset,
            sym_id: self.sym_id,
            reloc_kind: self.reloc_kind,
            addend: self.addend,
        }
    }
}

impl Clone for ObjReloc {
    open(pub) fn clone(&self) -> (c: ObjReloc)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for ObjReloc {
    open(pub) fn eq(&self, other: &ObjReloc) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.offset == other.offset
            && self.sym_id == other.sym_id
            && self.reloc_kind == other.reloc_kind
            && self.addend == other.addend
    }
    law eq_spec(a, b) by crush([ObjReloc::eq]);
}

/// Compiled object file with its symbol table and relocations (`ObjHash`).
pub struct ObjectFileRecord {
    /// Target triple identifier (`"aarch64-macos"`, `"x86_64-linux"`, `"aarch64-linux"`).
    pub target_arch: String,
    /// Exported and referenced symbol table entries.
    pub symbols: Vec<ObjSymbol>,
    /// All relocation entries checked by `link_check`.
    pub relocs: Vec<ObjReloc>,
    /// Raw ELF or Mach-O object file bytes.
    pub obj_bytes: Vec<u8>,
}

impl Drop for ObjectFileRecord {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ObjectFileRecord { target_arch, symbols, relocs, obj_bytes } = self;
        let _ = (target_arch, symbols, relocs, obj_bytes);
    }
}

// ---- 11. Image (`ObjectKind::Image`, tag 11) --------------------------------------------------------

/// Serialized `ProgCert` summary attached to a linked executable or library image.
pub struct ProgCertRecord {
    /// Digest of the linked executable/library bytes (`ImageHash`).
    pub image_hash: Digest,
    /// Ordered digests of every constituent function certificate key (`CertKey`).
    pub cert_keys: Vec<Digest>,
    /// Digest of the linked top-level `top_exe` / `exe_satisfies` theorem.
    pub link_thm_digest: Digest,
}

impl Drop for ProgCertRecord {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ProgCertRecord { image_hash: _, cert_keys, link_thm_digest: _ } = self;
        let _ = cert_keys;
    }
}

/// Linked executable or library image paired with its `ProgCertRecord` (`ImageHash`).
pub struct ImageRecord {
    /// Target triple identifier (`"aarch64-macos"`, `"x86_64-linux"`, `"aarch64-linux"`).
    pub target_arch: String,
    /// Entry symbol name (`"_start"` for executables).
    pub entry_symbol: String,
    /// Whole-program link certificate metadata.
    pub prog_cert: ProgCertRecord,
    /// Linked executable or library bytes checked by `--check-exe`.
    pub image_bytes: Vec<u8>,
}

impl Drop for ImageRecord {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ImageRecord { target_arch, entry_symbol, prog_cert, image_bytes } = self;
        let _ = (target_arch, entry_symbol, prog_cert, image_bytes);
    }
}

// ---- 12. Receipt (`ObjectKind::Receipt`, tag 12) ----------------------------------------------------

/// Composite receipt cache key `(unit_key, checker_identity)`.
pub struct ReceiptCacheKey {
    /// Canonical content digest of the verified unit.
    pub unit_key: Digest,
    /// Pinned checker identifier (e.g. `"learn-lean-gen-15ca658"`).
    pub checker_id: String,
    /// Pinned on-disk SHA-256 of the executed checker binary.
    pub binary_sha256: Digest256,
    /// Pinned SHA-256 of `tcb/checker/policy.toml`.
    pub policy_hash: Digest256,
}

impl Drop for ReceiptCacheKey {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ReceiptCacheKey { unit_key: _, checker_id, binary_sha256: _, policy_hash: _ } = self;
        let _ = checker_id;
    }
}

/// Stored checker verification receipt covering one supervised checker run (`ObjectKind::Receipt`).
pub struct ReceiptRecord {
    /// Composite lookup key `(unit_key, checker_identity)`.
    pub cache_key: ReceiptCacheKey,
    /// Transitive unit closure digest checked during this run.
    pub unit_closure_hash: Digest,
    /// Complete parsed `kernel::receipts::Receipt` (header, per-decl read sets & fired rules, verdict).
    pub receipt: Receipt,
}

impl Drop for ReceiptRecord {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ReceiptRecord { cache_key, unit_closure_hash: _, receipt } = self;
        let _ = (cache_key, receipt);
    }
}

// ---- Unified 12-kind typed payload sum --------------------------------------------------------------

/// Closed discriminated union of all 12 typed store object payloads.
pub enum SchemaPayload {
    /// Kind 1: `.tl` source bytes and item-comptime output.
    SourceUnit(SourceUnitRecord),
    /// Kind 2: model or machine interface record.
    Interface(InterfaceRecord),
    /// Kind 3: recursive Core₀ SCC record.
    Core0Scc(Core0SccRecord),
    /// Kind 4: single-dialect function arena record.
    FunArena(FunArenaRecord),
    /// Kind 5: checker witness record.
    Witness(WitnessRecord),
    /// Kind 6: exported kernel declaration record.
    Declaration(DeclarationRecord),
    /// Kind 7: statement-keyed proof success record.
    ProofSuccess(ProofSuccessRecord),
    /// Kind 8: `(stmt, tactic_hash, budget)`-keyed proof failure record.
    ProofFailure(ProofFailureRecord),
    /// Kind 9: checked function certificate record.
    Certificate(CertificateRecord),
    /// Kind 10: compiled object file record.
    ObjectFile(ObjectFileRecord),
    /// Kind 11: linked executable/library image record.
    Image(ImageRecord),
    /// Kind 12: supervised checker verification receipt record.
    Receipt(ReceiptRecord),
}

impl Drop for SchemaPayload {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            SchemaPayload::SourceUnit(r) => {
                let _ = r;
            }
            SchemaPayload::Interface(r) => {
                let _ = r;
            }
            SchemaPayload::Core0Scc(r) => {
                let _ = r;
            }
            SchemaPayload::FunArena(r) => {
                let _ = r;
            }
            SchemaPayload::Witness(r) => {
                let _ = r;
            }
            SchemaPayload::Declaration(r) => {
                let _ = r;
            }
            SchemaPayload::ProofSuccess(r) => {
                let _ = r;
            }
            SchemaPayload::ProofFailure(r) => {
                let _ = r;
            }
            SchemaPayload::Certificate(r) => {
                let _ = r;
            }
            SchemaPayload::ObjectFile(r) => {
                let _ = r;
            }
            SchemaPayload::Image(r) => {
                let _ = r;
            }
            SchemaPayload::Receipt(r) => {
                let _ = r;
            }
        }
    }
}

impl SchemaPayload {
    /// Returns the canonical `ObjectKind` corresponding to `self`.
    pub open(pub) fn kind(&self) -> (k: ObjectKind)
        ensures match self {
            SchemaPayload::SourceUnit(_) => k == ObjectKind::SourceUnit,
            SchemaPayload::Interface(_) => k == ObjectKind::Interface,
            SchemaPayload::Core0Scc(_) => k == ObjectKind::CoreScc,
            SchemaPayload::FunArena(_) => k == ObjectKind::FunArena,
            SchemaPayload::Witness(_) => k == ObjectKind::Witness,
            SchemaPayload::Declaration(_) => k == ObjectKind::Declaration,
            SchemaPayload::ProofSuccess(_) => k == ObjectKind::ProofSuccess,
            SchemaPayload::ProofFailure(_) => k == ObjectKind::ProofFailure,
            SchemaPayload::Certificate(_) => k == ObjectKind::Certificate,
            SchemaPayload::ObjectFile(_) => k == ObjectKind::ObjectFile,
            SchemaPayload::Image(_) => k == ObjectKind::Image,
            SchemaPayload::Receipt(_) => k == ObjectKind::Receipt,
        }
    {
        match self {
            SchemaPayload::SourceUnit(_) => ObjectKind::SourceUnit,
            SchemaPayload::Interface(_) => ObjectKind::Interface,
            SchemaPayload::Core0Scc(_) => ObjectKind::CoreScc,
            SchemaPayload::FunArena(_) => ObjectKind::FunArena,
            SchemaPayload::Witness(_) => ObjectKind::Witness,
            SchemaPayload::Declaration(_) => ObjectKind::Declaration,
            SchemaPayload::ProofSuccess(_) => ObjectKind::ProofSuccess,
            SchemaPayload::ProofFailure(_) => ObjectKind::ProofFailure,
            SchemaPayload::Certificate(_) => ObjectKind::Certificate,
            SchemaPayload::ObjectFile(_) => ObjectKind::ObjectFile,
            SchemaPayload::Image(_) => ObjectKind::Image,
            SchemaPayload::Receipt(_) => ObjectKind::Receipt,
        }
    }
}

// ---- Ghost canonical key specifications -------------------------------------------------------------

/// Encodes a `Digest256` (four big-endian 64-bit words) as 32 canonical bytes.
pub open(pub) ghost fn encode_digest256_spec(d: Digest256) -> Seq<u8> {
    encode_u64_le_spec(d.w0 as Nat)
        ++ encode_u64_le_spec(d.w1 as Nat)
        ++ encode_u64_le_spec(d.w2 as Nat)
        ++ encode_u64_le_spec(d.w3 as Nat)
}

/// Encodes a sequence of `(u64, Digest)` pairs canonically for `CertKeyData` hashing.
pub open(pub) ghost fn encode_fun_digests_spec(pairs: Seq<(u64, Digest)>, idx: Nat) -> Seq<u8>
    requires idx <= pairs.len()
    decreases pairs.len() - idx
{
    if idx == pairs.len() {
        Seq::empty()
    } else {
        let p = pairs.index_at(idx);
        encode_u64_le_spec(p.0 as Nat) ++ p.1.view() ++ encode_fun_digests_spec(pairs, idx + 1)
    }
}

/// Encodes a sequence of 32-byte `Digest`s canonically for `CertKeyData` rule hashing.
pub open(pub) ghost fn encode_digests_spec(ds: Seq<Digest>, idx: Nat) -> Seq<u8>
    requires idx <= ds.len()
    decreases ds.len() - idx
{
    if idx == ds.len() {
        Seq::empty()
    } else {
        ds.index_at(idx).view() ++ encode_digests_spec(ds, idx + 1)
    }
}

/// Canonical domain-separated preimage for `CertKeyData`.
pub open(pub) ghost fn cert_key_preimage_spec(
    fa: Digest,
    fb: Digest,
    w: Digest,
    callees: Seq<(u64, Digest)>,
    inlined_callees: Seq<(u64, Digest)>,
    rules: Seq<Digest>,
    checker: Digest,
) -> Seq<u8> {
    Seq::singleton(TAG_CERT_KEY)
        ++ fa.view()
        ++ fb.view()
        ++ w.view()
        ++ encode_u64_le_spec(callees.len())
        ++ encode_fun_digests_spec(callees, 0)
        ++ encode_u64_le_spec(inlined_callees.len())
        ++ encode_fun_digests_spec(inlined_callees, 0)
        ++ encode_u64_le_spec(rules.len())
        ++ encode_digests_spec(rules, 0)
        ++ checker.view()
}

/// Canonical BLAKE3 digest of a `CertKeyData`.
pub open(pub) ghost fn cert_key_digest_spec(
    fa: Digest,
    fb: Digest,
    w: Digest,
    callees: Seq<(u64, Digest)>,
    inlined_callees: Seq<(u64, Digest)>,
    rules: Seq<Digest>,
    checker: Digest,
) -> Digest {
    blake3_spec(cert_key_preimage_spec(fa, fb, w, callees, inlined_callees, rules, checker))
}

/// Canonical domain-separated preimage for a deterministic `ProofFailureKey`.
pub open(pub) ghost fn proof_failure_key_preimage_spec(key: ProofFailureKey) -> Seq<u8> {
    Seq::singleton(TAG_FAILURE_KEY)
        ++ key.stmt_hash.view()
        ++ key.tactic_hash.view()
        ++ encode_u64_le_spec(key.budget_steps as Nat)
}

/// Canonical BLAKE3 digest of a deterministic `ProofFailureKey`.
pub open(pub) ghost fn proof_failure_key_digest_spec(key: ProofFailureKey) -> Digest {
    blake3_spec(proof_failure_key_preimage_spec(key))
}

/// Canonical domain-separated preimage for a `ReceiptCacheKey` (`(unit_key, checker_identity)`).
pub open(pub) ghost fn receipt_cache_key_preimage_spec(
    unit_key: Digest,
    checker_id: Seq<u8>,
    binary_sha256: Digest256,
    policy_hash: Digest256,
) -> Seq<u8> {
    Seq::singleton(TAG_RECEIPT_KEY)
        ++ unit_key.view()
        ++ encode_u64_le_spec(checker_id.len())
        ++ checker_id
        ++ encode_digest256_spec(binary_sha256)
        ++ encode_digest256_spec(policy_hash)
}

/// Canonical BLAKE3 digest of a `ReceiptCacheKey`.
pub open(pub) ghost fn receipt_cache_key_digest_spec(
    unit_key: Digest,
    checker_id: Seq<u8>,
    binary_sha256: Digest256,
    policy_hash: Digest256,
) -> Digest {
    blake3_spec(receipt_cache_key_preimage_spec(unit_key, checker_id, binary_sha256, policy_hash))
}

/// Canonical domain-separated preimage for a model or machine interface digest.
pub open(pub) ghost fn interface_digest_preimage_spec(
    kind: InterfaceKind,
    fun_id: u64,
    h0: Digest,
    h1: Digest,
    h2: Digest,
    h3: Digest,
    flag: u8,
) -> Seq<u8> {
    Seq::singleton(kind.tag_byte())
        ++ encode_u64_le_spec(fun_id as Nat)
        ++ h0.view()
        ++ h1.view()
        ++ h2.view()
        ++ h3.view()
        ++ Seq::singleton(flag)
}

/// Canonical BLAKE3 digest for a `ModelInterfaceRecord` or `MachineInterfaceRecord`.
pub open(pub) ghost fn interface_digest_spec(
    kind: InterfaceKind,
    fun_id: u64,
    h0: Digest,
    h1: Digest,
    h2: Digest,
    h3: Digest,
    flag: u8,
) -> Digest {
    blake3_spec(interface_digest_preimage_spec(kind, fun_id, h0, h1, h2, h3, flag))
}

// ---- Internal canonical `"TLS2"` wire-encoding and decoding helpers ---------------------------------

/// Maps every `WellKnown` constant to its canonical dense tag (`0..WELL_KNOWN_COUNT`) matching
/// `tcb::spec::prims::well_known_at`.
pub(crate) fn well_known_tag(w: &WellKnown) -> (t: u8)
    ensures (t as usize) < WELL_KNOWN_COUNT
{
    match w {
        WellKnown::Nat => 0u8,
        WellKnown::NatZero => 1u8,
        WellKnown::NatSucc => 2u8,
        WellKnown::NatRec => 3u8,
        WellKnown::NatAdd => 4u8,
        WellKnown::NatSub => 5u8,
        WellKnown::NatMul => 6u8,
        WellKnown::NatDiv => 7u8,
        WellKnown::NatMod => 8u8,
        WellKnown::NatPow => 9u8,
        WellKnown::NatGcd => 10u8,
        WellKnown::NatBeq => 11u8,
        WellKnown::NatBle => 12u8,
        WellKnown::NatLand => 13u8,
        WellKnown::NatLor => 14u8,
        WellKnown::NatXor => 15u8,
        WellKnown::NatShiftLeft => 16u8,
        WellKnown::NatShiftRight => 17u8,
        WellKnown::Bool => 18u8,
        WellKnown::BoolTrue => 19u8,
        WellKnown::BoolFalse => 20u8,
        WellKnown::String => 21u8,
        WellKnown::StringOfList => 22u8,
        WellKnown::StringMk => 23u8,
        WellKnown::Char => 24u8,
        WellKnown::CharOfNat => 25u8,
        WellKnown::List => 26u8,
        WellKnown::ListNil => 27u8,
        WellKnown::ListCons => 28u8,
        WellKnown::Eq => 29u8,
        WellKnown::EqRefl => 30u8,
        WellKnown::EqRec => 31u8,
        WellKnown::Quot => 32u8,
        WellKnown::QuotMk => 33u8,
        WellKnown::QuotLift => 34u8,
        WellKnown::QuotInd => 35u8,
        WellKnown::QuotSound => 36u8,
        WellKnown::Propext => 37u8,
        WellKnown::True => 38u8,
        WellKnown::TrueIntro => 39u8,
        WellKnown::False => 40u8,
        WellKnown::UInt8 => 41u8,
        WellKnown::UInt16 => 42u8,
        WellKnown::UInt32 => 43u8,
        WellKnown::UInt64 => 44u8,
        WellKnown::BitVec => 45u8,
        WellKnown::Int => 46u8,
        WellKnown::IntOfNat => 47u8,
        WellKnown::IntNegSucc => 48u8,
        WellKnown::IntTdiv => 49u8,
        WellKnown::IntTmod => 50u8,
        WellKnown::IntEdiv => 51u8,
        WellKnown::IntEmod => 52u8,
    }
}

fn push_u32_le(dst: &mut Vec<u8>, v: u32) with Alloc {
    let bs: [u8; 4] = [
        u8::truncate(v),
        u8::truncate(v >> 8u32),
        u8::truncate(v >> 16u32),
        u8::truncate(v >> 24u32),
    ];
    dst.extend_from_slice(bs.as_slice());
}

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

fn push_i64_le(dst: &mut Vec<u8>, v: i64) with Alloc {
    push_u64_le(dst, v.cast_unsigned());
}

fn push_bool(dst: &mut Vec<u8>, v: bool) with Alloc {
    dst.push(if v { 1u8 } else { 0u8 });
}

fn push_bytes(dst: &mut Vec<u8>, bs: &[u8]) with Alloc {
    push_u64_le(dst, bs.len() as u64);
    dst.extend_from_slice(bs);
}

fn push_str(dst: &mut Vec<u8>, s: &str) with Alloc {
    push_bytes(dst, s.as_bytes());
}

fn push_digest(dst: &mut Vec<u8>, d: &Digest) with Alloc {
    dst.extend_from_slice(d.as_bytes().as_slice());
}

fn push_digest256(dst: &mut Vec<u8>, d: &Digest256) with Alloc {
    push_u64_le(dst, d.w0);
    push_u64_le(dst, d.w1);
    push_u64_le(dst, d.w2);
    push_u64_le(dst, d.w3);
}

fn push_opt_digest(dst: &mut Vec<u8>, opt: &Option<Digest>) with Alloc {
    match opt {
        Option::None => dst.push(0u8),
        Option::Some(d) => {
            dst.push(1u8);
            push_digest(dst, d);
        }
    }
}

fn push_opt_digest256(dst: &mut Vec<u8>, opt: &Option<Digest256>) with Alloc {
    match opt {
        Option::None => dst.push(0u8),
        Option::Some(d) => {
            dst.push(1u8);
            push_digest256(dst, d);
        }
    }
}

fn push_object_key(dst: &mut Vec<u8>, k: &ObjectKey) with Alloc {
    dst.push(k.kind.tag_byte());
    push_digest(dst, &k.digest);
}

fn push_structured_name(dst: &mut Vec<u8>, name: &StructuredName) with Alloc {
    push_u64_le(dst, name.components.len() as u64);
    for i in 0usize..name.components.len() {
        match &name.components[i] {
            NameComponent::Str(s) => {
                dst.push(1u8);
                push_str(dst, s.as_str());
            }
            NameComponent::Num(n) => {
                dst.push(2u8);
                push_u64_le(dst, *n);
            }
        }
    }
}

fn lookup_kind_tag(k: LookupKind) -> u8 {
    match k {
        LookupKind::ConstType => 1u8,
        LookupKind::ConstValue => 2u8,
        LookupKind::InductiveData => 3u8,
    }
}

fn push_read_set_entry(dst: &mut Vec<u8>, e: &ReadSetEntry) with Alloc {
    push_structured_name(dst, &e.const_name);
    dst.push(lookup_kind_tag(e.kind));
    match &e.outcome {
        ReadOutcome::Missing => dst.push(0u8),
        ReadOutcome::Found(d) => {
            dst.push(1u8);
            push_digest(dst, d);
        }
    }
}

fn push_fired_rule(dst: &mut Vec<u8>, r: &FiredRule) with Alloc {
    push_structured_name(dst, &r.rule_name);
    dst.push(well_known_tag(&r.well_known));
    push_digest256(dst, &r.pinned_def_hash);
}

fn checker_kind_tag(k: &CheckerKind) -> u8 {
    match k {
        CheckerKind::LeanGen => 1u8,
        CheckerKind::LeanGenRef => 2u8,
        CheckerKind::TlReplay => 3u8,
        CheckerKind::Nanoda => 4u8,
    }
}

fn check_mode_tag(m: CheckMode) -> u8 {
    match m {
        CheckMode::FreshProcess => 1u8,
        CheckMode::ResidentServer => 2u8,
        CheckMode::InProcessDev => 3u8,
    }
}

fn receipt_decl_kind_tag(k: ReceiptDeclKind) -> u8 {
    match k {
        ReceiptDeclKind::Def => 1u8,
        ReceiptDeclKind::Thm => 2u8,
        ReceiptDeclKind::Opaque => 3u8,
        ReceiptDeclKind::Quot => 4u8,
        ReceiptDeclKind::Inductive => 5u8,
        ReceiptDeclKind::Ctor => 6u8,
        ReceiptDeclKind::Rec => 7u8,
        ReceiptDeclKind::Axiom => 8u8,
    }
}

fn push_exit_class(dst: &mut Vec<u8>, cls: &SupervisedExitClass) with Alloc {
    match cls {
        SupervisedExitClass::Accepted => dst.push(1u8),
        SupervisedExitClass::Refused { exit_code } => {
            dst.push(2u8);
            dst.push(*exit_code);
        }
        SupervisedExitClass::Limit { exit_code } => {
            dst.push(3u8);
            dst.push(*exit_code);
        }
        SupervisedExitClass::BadInput { exit_code } => {
            dst.push(4u8);
            dst.push(*exit_code);
        }
        SupervisedExitClass::Internal { exit_code } => {
            dst.push(5u8);
            dst.push(*exit_code);
        }
        SupervisedExitClass::KilledBySignal { sig, core_dumped } => {
            dst.push(6u8);
            dst.push(*sig);
            push_bool(dst, *core_dumped);
        }
        SupervisedExitClass::Stopped { stop_sig } => {
            dst.push(7u8);
            dst.push(*stop_sig);
        }
        SupervisedExitClass::WallTimeout => dst.push(8u8),
    }
}

fn push_receipt(dst: &mut Vec<u8>, rec: &Receipt) with Alloc {
    let hdr = &rec.header;
    push_u32_le(dst, hdr.schema_version);
    dst.push(checker_kind_tag(&hdr.checker_kind));
    push_str(dst, hdr.checker_id.as_str());
    push_digest256(dst, &hdr.binary_sha256);
    push_str(dst, hdr.configuration.as_str());
    push_u64_le(dst, hdr.flags.len() as u64);
    for i in 0usize..hdr.flags.len() {
        push_str(dst, hdr.flags[i].as_str());
    }
    push_str(dst, hdr.policy_id.as_str());
    push_digest256(dst, &hdr.policy_hash);
    push_u64_le(dst, hdr.stack_budget_bytes);
    push_digest256(dst, &hdr.base_image_hash);
    push_opt_digest256(dst, &hdr.start_image_hash);
    push_u64_le(dst, hdr.start_prefix_mark);
    push_opt_digest256(dst, &hdr.end_image_hash);
    push_digest(dst, &hdr.stream_blake3);
    dst.push(check_mode_tag(hdr.mode));

    push_u64_le(dst, rec.decls.len() as u64);
    for i in 0usize..rec.decls.len() {
        let d = &rec.decls[i];
        push_structured_name(dst, &d.name);
        dst.push(receipt_decl_kind_tag(d.kind));
        push_digest(dst, &d.checker_key);
        push_u64_le(dst, d.axioms.len() as u64);
        for a_i in 0usize..d.axioms.len() {
            push_structured_name(dst, &d.axioms[a_i]);
        }
        push_u64_le(dst, d.read_set.len() as u64);
        for r_i in 0usize..d.read_set.len() {
            push_read_set_entry(dst, &d.read_set[r_i]);
        }
        push_u64_le(dst, d.fired_rules.len() as u64);
        for f_i in 0usize..d.fired_rules.len() {
            push_fired_rule(dst, &d.fired_rules[f_i]);
        }
        push_u64_le(dst, d.enter_steps);
    }

    push_exit_class(dst, &rec.verdict.exit_class);
    push_u32_le(dst, rec.verdict.raw_wait_status);
    push_u64_le(dst, rec.verdict.verified_declarations);
    push_u64_le(dst, rec.verdict.unsafe_or_partial_observed);
    push_u64_le(dst, rec.verdict.wall_elapsed_ms);
}

fn read_u8(src: &[u8], pos: &mut usize) -> (r: Result<u8, SchemaError>)
    requires *pos <= src.len()
    ensures *pos <= src.len()
{
    if *pos >= src.len() {
        return Result::Err(SchemaError::Truncated);
    }
    let b = src[*pos];
    *pos += 1usize;
    Result::Ok(b)
}

fn read_bool(src: &[u8], pos: &mut usize) -> (r: Result<bool, SchemaError>)
    requires *pos <= src.len()
    ensures *pos <= src.len()
{
    match read_u8(src, pos)? {
        0u8 => Result::Ok(false),
        1u8 => Result::Ok(true),
        other => Result::Err(SchemaError::UnknownTag(other)),
    }
}

fn read_u32_le(src: &[u8], pos: &mut usize) -> (r: Result<u32, SchemaError>)
    requires *pos <= src.len()
    ensures *pos <= src.len()
{
    if (src.len() - *pos) < 4usize {
        return Result::Err(SchemaError::Truncated);
    }
    let off = *pos;
    let b0: u32 = src[off] as u32;
    let b1: u32 = (src[off + 1usize] as u32) << 8u32;
    let b2: u32 = (src[off + 2usize] as u32) << 16u32;
    let b3: u32 = (src[off + 3usize] as u32) << 24u32;
    *pos = off + 4usize;
    Result::Ok(((b0 | b1) | b2) | b3)
}

fn read_u64_le(src: &[u8], pos: &mut usize) -> (r: Result<u64, SchemaError>)
    requires *pos <= src.len()
    ensures *pos <= src.len()
{
    if (src.len() - *pos) < 8usize {
        return Result::Err(SchemaError::Truncated);
    }
    let off = *pos;
    let b0: u64 = src[off] as u64;
    let b1: u64 = (src[off + 1usize] as u64) << 8u32;
    let b2: u64 = (src[off + 2usize] as u64) << 16u32;
    let b3: u64 = (src[off + 3usize] as u64) << 24u32;
    let b4: u64 = (src[off + 4usize] as u64) << 32u32;
    let b5: u64 = (src[off + 5usize] as u64) << 40u32;
    let b6: u64 = (src[off + 6usize] as u64) << 48u32;
    let b7: u64 = (src[off + 7usize] as u64) << 56u32;
    *pos = off + 8usize;
    Result::Ok(((((((b0 | b1) | b2) | b3) | b4) | b5) | b6) | b7)
}

fn read_i64_le(src: &[u8], pos: &mut usize) -> (r: Result<i64, SchemaError>)
    requires *pos <= src.len()
    ensures *pos <= src.len()
{
    let raw = read_u64_le(src, pos)?;
    Result::Ok(raw.cast_signed())
}

fn read_len_checked(src: &[u8], pos: &mut usize, min_elem_bytes: usize) -> (r: Result<usize, SchemaError>)
    requires *pos <= src.len() && min_elem_bytes >= 1usize
    ensures *pos <= src.len()
    ensures match r {
        Result::Ok(n) => n <= (src.len() - *pos) / min_elem_bytes,
        Result::Err(_) => true,
    }
{
    let count_u64 = read_u64_le(src, pos)?;
    let rem = src.len() - *pos;
    let max_count = rem / min_elem_bytes;
    let count: usize = count_u64 as usize;
    if count > max_count {
        return Result::Err(SchemaError::Truncated);
    }
    Result::Ok(count)
}

fn read_bytes(src: &[u8], pos: &mut usize) -> (r: Result<Vec<u8>, SchemaError>) with Alloc
    requires *pos <= src.len()
    ensures *pos <= src.len()
{
    let n = read_len_checked(src, pos, 1usize)?;
    let off = *pos;
    let mut out = Vec::<u8>::with_capacity(n);
    out.extend_from_slice(src.sub_slice(off, off + n));
    *pos = off + n;
    Result::Ok(out)
}

fn read_string(src: &[u8], pos: &mut usize) -> (r: Result<String, SchemaError>) with Alloc
    requires *pos <= src.len()
    ensures *pos <= src.len()
{
    let bs = read_bytes(src, pos)?;
    match String::from_utf8(bs) {
        Result::Ok(s) => Result::Ok(s),
        Result::Err(_) => Result::Err(SchemaError::InvalidUtf8),
    }
}

fn read_digest(src: &[u8], pos: &mut usize) -> (r: Result<Digest, SchemaError>)
    requires *pos <= src.len()
    ensures *pos <= src.len()
{
    if (src.len() - *pos) < 32usize {
        return Result::Err(SchemaError::Truncated);
    }
    let off = *pos;
    let mut buf: [u8; 32] = splat::<u8, 32>(0u8);
    for i in 0usize..32usize {
        buf[i] = src[off + i];
    }
    *pos = off + 32usize;
    Result::Ok(Digest::from_bytes(buf))
}

fn read_digest256(src: &[u8], pos: &mut usize) -> (r: Result<Digest256, SchemaError>)
    requires *pos <= src.len()
    ensures *pos <= src.len()
{
    let w0 = read_u64_le(src, pos)?;
    let w1 = read_u64_le(src, pos)?;
    let w2 = read_u64_le(src, pos)?;
    let w3 = read_u64_le(src, pos)?;
    Result::Ok(Digest256 { w0, w1, w2, w3 })
}

fn read_opt_digest(src: &[u8], pos: &mut usize) -> (r: Result<Option<Digest>, SchemaError>)
    requires *pos <= src.len()
    ensures *pos <= src.len()
{
    match read_u8(src, pos)? {
        0u8 => Result::Ok(Option::None),
        1u8 => Result::Ok(Option::Some(read_digest(src, pos)?)),
        other => Result::Err(SchemaError::UnknownTag(other)),
    }
}

fn read_opt_digest256(src: &[u8], pos: &mut usize) -> (r: Result<Option<Digest256>, SchemaError>)
    requires *pos <= src.len()
    ensures *pos <= src.len()
{
    match read_u8(src, pos)? {
        0u8 => Result::Ok(Option::None),
        1u8 => Result::Ok(Option::Some(read_digest256(src, pos)?)),
        other => Result::Err(SchemaError::UnknownTag(other)),
    }
}

fn read_object_key(src: &[u8], pos: &mut usize) -> (r: Result<ObjectKey, SchemaError>)
    requires *pos <= src.len()
    ensures *pos <= src.len()
{
    let tag = read_u8(src, pos)?;
    let Option::Some(kind) = ObjectKind::from_tag_byte(tag) else {
        return Result::Err(SchemaError::UnknownTag(tag));
    };
    let digest = read_digest(src, pos)?;
    Result::Ok(ObjectKey { kind, digest })
}

fn read_structured_name(src: &[u8], pos: &mut usize) -> (r: Result<StructuredName, SchemaError>) with Alloc
    requires *pos <= src.len()
    ensures *pos <= src.len()
{
    let n = read_len_checked(src, pos, 9usize)?;
    let mut components = Vec::<NameComponent>::with_capacity(n);
    for _i in 0usize..n {
        let tag = read_u8(src, pos)?;
        if tag == 1u8 {
            let s = read_string(src, pos)?;
            components.push(NameComponent::Str(s));
        } else if tag == 2u8 {
            let num = read_u64_le(src, pos)?;
            components.push(NameComponent::Num(num));
        } else {
            return Result::Err(SchemaError::UnknownTag(tag));
        }
    }
    Result::Ok(StructuredName { components })
}

fn read_read_set_entry(src: &[u8], pos: &mut usize) -> (r: Result<ReadSetEntry, SchemaError>) with Alloc
    requires *pos <= src.len()
    ensures *pos <= src.len()
{
    let const_name = read_structured_name(src, pos)?;
    let kind_tag = read_u8(src, pos)?;
    let kind = match kind_tag {
        1u8 => LookupKind::ConstType,
        2u8 => LookupKind::ConstValue,
        3u8 => LookupKind::InductiveData,
        other => return Result::Err(SchemaError::UnknownTag(other)),
    };
    let out_tag = read_u8(src, pos)?;
    let outcome = match out_tag {
        0u8 => ReadOutcome::Missing,
        1u8 => ReadOutcome::Found(read_digest(src, pos)?),
        other => return Result::Err(SchemaError::UnknownTag(other)),
    };
    Result::Ok(ReadSetEntry { const_name, kind, outcome })
}

fn read_fired_rule(src: &[u8], pos: &mut usize) -> (r: Result<FiredRule, SchemaError>) with Alloc
    requires *pos <= src.len()
    ensures *pos <= src.len()
{
    let rule_name = read_structured_name(src, pos)?;
    let wk_tag = read_u8(src, pos)?;
    let wk_idx = wk_tag as usize;
    if wk_idx >= WELL_KNOWN_COUNT {
        return Result::Err(SchemaError::UnknownTag(wk_tag));
    }
    let well_known = well_known_at(wk_idx);
    let pinned_def_hash = read_digest256(src, pos)?;
    Result::Ok(FiredRule { rule_name, well_known, pinned_def_hash })
}

fn read_decl_role(src: &[u8], pos: &mut usize) -> (r: Result<DeclRole, SchemaError>)
    requires *pos <= src.len()
    ensures *pos <= src.len()
{
    match read_u8(src, pos)? {
        1u8 => Result::Ok(DeclRole::ModelGen),
        2u8 => Result::Ok(DeclRole::ModelInst),
        3u8 => Result::Ok(DeclRole::Obligation),
        4u8 => Result::Ok(DeclRole::Law),
        5u8 => Result::Ok(DeclRole::CertStmt),
        6u8 => Result::Ok(DeclRole::AuxDef),
        other => Result::Err(SchemaError::UnknownTag(other)),
    }
}

fn read_failure_reason(src: &[u8], pos: &mut usize) -> (r: Result<FailureReason, SchemaError>)
    requires *pos <= src.len()
    ensures *pos <= src.len()
{
    match read_u8(src, pos)? {
        1u8 => Result::Ok(FailureReason::BudgetExhausted),
        2u8 => Result::Ok(FailureReason::NoCertificate),
        3u8 => Result::Ok(FailureReason::SubgoalUnproved),
        4u8 => Result::Ok(FailureReason::TacticRefused),
        5u8 => Result::Ok(FailureReason::WorkerTrapped),
        other => Result::Err(SchemaError::UnknownTag(other)),
    }
}

fn read_exit_class(src: &[u8], pos: &mut usize) -> (r: Result<SupervisedExitClass, SchemaError>)
    requires *pos <= src.len()
    ensures *pos <= src.len()
{
    match read_u8(src, pos)? {
        1u8 => Result::Ok(SupervisedExitClass::Accepted),
        2u8 => Result::Ok(SupervisedExitClass::Refused { exit_code: read_u8(src, pos)? }),
        3u8 => Result::Ok(SupervisedExitClass::Limit { exit_code: read_u8(src, pos)? }),
        4u8 => Result::Ok(SupervisedExitClass::BadInput { exit_code: read_u8(src, pos)? }),
        5u8 => Result::Ok(SupervisedExitClass::Internal { exit_code: read_u8(src, pos)? }),
        6u8 => {
            let sig = read_u8(src, pos)?;
            let core_dumped = read_bool(src, pos)?;
            Result::Ok(SupervisedExitClass::KilledBySignal { sig, core_dumped })
        }
        7u8 => Result::Ok(SupervisedExitClass::Stopped { stop_sig: read_u8(src, pos)? }),
        8u8 => Result::Ok(SupervisedExitClass::WallTimeout),
        other => Result::Err(SchemaError::UnknownTag(other)),
    }
}

fn read_receipt(src: &[u8], pos: &mut usize) -> (r: Result<Receipt, SchemaError>) with Alloc
    requires *pos <= src.len()
    ensures *pos <= src.len()
{
    let schema_version = read_u32_le(src, pos)?;
    let checker_kind = match read_u8(src, pos)? {
        1u8 => CheckerKind::LeanGen,
        2u8 => CheckerKind::LeanGenRef,
        3u8 => CheckerKind::TlReplay,
        4u8 => CheckerKind::Nanoda,
        other => return Result::Err(SchemaError::UnknownTag(other)),
    };
    let checker_id = read_string(src, pos)?;
    let binary_sha256 = read_digest256(src, pos)?;
    let configuration = read_string(src, pos)?;
    let flag_count = read_len_checked(src, pos, 8usize)?;
    let mut flags = Vec::<String>::with_capacity(flag_count);
    for _i in 0usize..flag_count {
        flags.push(read_string(src, pos)?);
    }
    let policy_id = read_string(src, pos)?;
    let policy_hash = read_digest256(src, pos)?;
    let stack_budget_bytes = read_u64_le(src, pos)?;
    let base_image_hash = read_digest256(src, pos)?;
    let start_image_hash = read_opt_digest256(src, pos)?;
    let start_prefix_mark = read_u64_le(src, pos)?;
    let end_image_hash = read_opt_digest256(src, pos)?;
    let stream_blake3 = read_digest(src, pos)?;
    let mode = match read_u8(src, pos)? {
        1u8 => CheckMode::FreshProcess,
        2u8 => CheckMode::ResidentServer,
        3u8 => CheckMode::InProcessDev,
        other => return Result::Err(SchemaError::UnknownTag(other)),
    };

    let header = ReceiptHeader {
        schema_version,
        checker_kind,
        checker_id,
        binary_sha256,
        configuration,
        flags,
        policy_id,
        policy_hash,
        stack_budget_bytes,
        base_image_hash,
        start_image_hash,
        start_prefix_mark,
        end_image_hash,
        stream_blake3,
        mode,
    };

    let decl_count = read_len_checked(src, pos, 73usize)?;
    let mut decls = Vec::<DeclReceipt>::with_capacity(decl_count);
    for _i in 0usize..decl_count {
        let name = read_structured_name(src, pos)?;
        let kind = match read_u8(src, pos)? {
            1u8 => ReceiptDeclKind::Def,
            2u8 => ReceiptDeclKind::Thm,
            3u8 => ReceiptDeclKind::Opaque,
            4u8 => ReceiptDeclKind::Quot,
            5u8 => ReceiptDeclKind::Inductive,
            6u8 => ReceiptDeclKind::Ctor,
            7u8 => ReceiptDeclKind::Rec,
            8u8 => ReceiptDeclKind::Axiom,
            other => return Result::Err(SchemaError::UnknownTag(other)),
        };
        let checker_key = read_digest(src, pos)?;

        let ax_count = read_len_checked(src, pos, 8usize)?;
        let mut axioms = Vec::<StructuredName>::with_capacity(ax_count);
        for _a in 0usize..ax_count {
            axioms.push(read_structured_name(src, pos)?);
        }

        let rs_count = read_len_checked(src, pos, 10usize)?;
        let mut read_set = Vec::<ReadSetEntry>::with_capacity(rs_count);
        for _r in 0usize..rs_count {
            read_set.push(read_read_set_entry(src, pos)?);
        }

        let fr_count = read_len_checked(src, pos, 41usize)?;
        let mut fired_rules = Vec::<FiredRule>::with_capacity(fr_count);
        for _f in 0usize..fr_count {
            fired_rules.push(read_fired_rule(src, pos)?);
        }

        let enter_steps = read_u64_le(src, pos)?;
        decls.push(DeclReceipt {
            name,
            kind,
            checker_key,
            axioms,
            read_set,
            fired_rules,
            enter_steps,
        });
    }

    let exit_class = read_exit_class(src, pos)?;
    let raw_wait_status = read_u32_le(src, pos)?;
    let verified_declarations = read_u64_le(src, pos)?;
    let unsafe_or_partial_observed = read_u64_le(src, pos)?;
    let wall_elapsed_ms = read_u64_le(src, pos)?;
    let verdict = ReceiptVerdict {
        exit_class,
        raw_wait_status,
        verified_declarations,
        unsafe_or_partial_observed,
        wall_elapsed_ms,
    };

    Result::Ok(Receipt { header, decls, verdict })
}

// ---- Exec key-derivation & canonical binary encoding/decoding APIs ----------------------------------

/// Computes the canonical domain-separated `Digest` of `ModelInterfaceRecord`.
pub fn model_interface_digest(rec: &ModelInterfaceRecord) -> (d: Digest)
    ensures d == interface_digest_spec(
        InterfaceKind::Model,
        rec.fun_id,
        rec.signature_hash,
        rec.contracts_hash,
        rec.effect_row_hash,
        rec.model_type_hash,
        if rec.is_open_in_scope { 1u8 } else { 0u8 },
    )
{
    let flag: u8 = if rec.is_open_in_scope { 1u8 } else { 0u8 };
    let mut h = Blake3Hasher::new();
    h.update(&[TAG_IFACE_MODEL]);
    h.update_u64_le(rec.fun_id);
    h.update(rec.signature_hash.as_bytes().as_slice());
    h.update(rec.contracts_hash.as_bytes().as_slice());
    h.update(rec.effect_row_hash.as_bytes().as_slice());
    h.update(rec.model_type_hash.as_bytes().as_slice());
    h.update(&[flag]);
    h.finalize()
}

/// Computes the canonical domain-separated `Digest` of `MachineInterfaceRecord`.
pub fn machine_interface_digest(rec: &MachineInterfaceRecord) -> (d: Digest)
    ensures d == interface_digest_spec(
        InterfaceKind::Machine,
        rec.fun_id,
        rec.footprint_hash,
        rec.conv_hash,
        rec.layout_hash,
        rec.contract_hash,
        0u8,
    )
{
    let mut h = Blake3Hasher::new();
    h.update(&[TAG_IFACE_MACHINE]);
    h.update_u64_le(rec.fun_id);
    h.update(rec.footprint_hash.as_bytes().as_slice());
    h.update(rec.conv_hash.as_bytes().as_slice());
    h.update(rec.layout_hash.as_bytes().as_slice());
    h.update(rec.contract_hash.as_bytes().as_slice());
    h.update(&[0u8]);
    h.finalize()
}

/// Computes the canonical `Digest` for `CertKeyData`.
pub fn cert_key_digest(key: &CertKeyData) -> (d: Digest)
    ensures d == cert_key_digest_spec(
        key.fa,
        key.fb,
        key.w,
        key.callees.view(),
        key.inlined_callees.view(),
        key.rules.view(),
        key.checker,
    )
{
    let mut h = Blake3Hasher::new();
    h.update(&[TAG_CERT_KEY]);
    h.update(key.fa.as_bytes().as_slice());
    h.update(key.fb.as_bytes().as_slice());
    h.update(key.w.as_bytes().as_slice());
    h.update_u64_le(key.callees.len() as u64);
    for i in 0usize..key.callees.len() {
        h.update_u64_le(key.callees[i].0);
        h.update(key.callees[i].1.as_bytes().as_slice());
    }
    h.update_u64_le(key.inlined_callees.len() as u64);
    for i in 0usize..key.inlined_callees.len() {
        h.update_u64_le(key.inlined_callees[i].0);
        h.update(key.inlined_callees[i].1.as_bytes().as_slice());
    }
    h.update_u64_le(key.rules.len() as u64);
    for i in 0usize..key.rules.len() {
        h.update(key.rules[i].as_bytes().as_slice());
    }
    h.update(key.checker.as_bytes().as_slice());
    h.finalize()
}

/// Computes the canonical `Digest` for a deterministic `ProofFailureKey`.
pub fn proof_failure_key_digest(key: &ProofFailureKey) -> (d: Digest)
    ensures d == proof_failure_key_digest_spec(*key)
{
    let mut h = Blake3Hasher::new();
    h.update(&[TAG_FAILURE_KEY]);
    h.update(key.stmt_hash.as_bytes().as_slice());
    h.update(key.tactic_hash.as_bytes().as_slice());
    h.update_u64_le(key.budget_steps);
    h.finalize()
}

/// Computes the canonical `Digest` for a `ReceiptCacheKey` (`(unit_key, checker_identity)`).
pub fn receipt_cache_key_digest(key: &ReceiptCacheKey) -> (d: Digest)
    ensures d == receipt_cache_key_digest_spec(
        key.unit_key,
        key.checker_id.view(),
        key.binary_sha256,
        key.policy_hash,
    )
{
    let mut h = Blake3Hasher::new();
    h.update(&[TAG_RECEIPT_KEY]);
    h.update(key.unit_key.as_bytes().as_slice());
    h.update_u64_le(key.checker_id.len() as u64);
    h.update(key.checker_id.as_bytes());
    h.update_u64_le(key.binary_sha256.w0);
    h.update_u64_le(key.binary_sha256.w1);
    h.update_u64_le(key.binary_sha256.w2);
    h.update_u64_le(key.binary_sha256.w3);
    h.update_u64_le(key.policy_hash.w0);
    h.update_u64_le(key.policy_hash.w1);
    h.update_u64_le(key.policy_hash.w2);
    h.update_u64_le(key.policy_hash.w3);
    h.finalize()
}

/// Encodes any of the 12 typed `SchemaPayload` variants into canonical `"TLS2"` binary wire bytes.
pub fn encode_payload(payload: &SchemaPayload) -> (bytes: Vec<u8>) with Alloc
    ensures bytes.len() >= 9usize
{
    let mut out = Vec::<u8>::with_capacity(64usize);
    out.extend_from_slice(SCHEMA_MAGIC.as_slice());
    push_u32_le(&mut out, SCHEMA_VERSION);
    out.push(payload.kind().tag_byte());

    match payload {
        SchemaPayload::SourceUnit(rec) => {
            push_str(&mut out, rec.unit_path.as_str());
            push_bytes(&mut out, rec.source_bytes.as_slice());
            push_bytes(&mut out, rec.comptime_items.as_slice());
            push_u64_le(&mut out, rec.comptime_deps.len() as u64);
            for i in 0usize..rec.comptime_deps.len() {
                push_digest(&mut out, &rec.comptime_deps[i]);
            }
        }
        SchemaPayload::Interface(iface) => match iface {
            InterfaceRecord::Model(m) => {
                out.push(TAG_IFACE_MODEL);
                push_u64_le(&mut out, m.fun_id);
                push_digest(&mut out, &m.signature_hash);
                push_digest(&mut out, &m.contracts_hash);
                push_digest(&mut out, &m.effect_row_hash);
                push_digest(&mut out, &m.model_type_hash);
                push_bool(&mut out, m.is_open_in_scope);
                push_bytes(&mut out, m.payload.as_slice());
            }
            InterfaceRecord::Machine(m) => {
                out.push(TAG_IFACE_MACHINE);
                push_u64_le(&mut out, m.fun_id);
                push_digest(&mut out, &m.footprint_hash);
                push_digest(&mut out, &m.conv_hash);
                push_digest(&mut out, &m.layout_hash);
                push_digest(&mut out, &m.contract_hash);
                push_bytes(&mut out, m.payload.as_slice());
            }
        }
        SchemaPayload::Core0Scc(rec) => {
            push_u64_le(&mut out, rec.member_fun_ids.len() as u64);
            for i in 0usize..rec.member_fun_ids.len() {
                push_u64_le(&mut out, rec.member_fun_ids[i]);
            }
            push_u64_le(&mut out, rec.model_iface_deps.len() as u64);
            for i in 0usize..rec.model_iface_deps.len() {
                push_u64_le(&mut out, rec.model_iface_deps[i].0);
                push_digest(&mut out, &rec.model_iface_deps[i].1);
            }
            push_u64_le(&mut out, rec.open_callee_deps.len() as u64);
            for i in 0usize..rec.open_callee_deps.len() {
                push_u64_le(&mut out, rec.open_callee_deps[i].callee_fun_id);
                push_digest(&mut out, &rec.open_callee_deps[i].impl_hash);
            }
            push_bytes(&mut out, rec.core0_bytes.as_slice());
        }
        SchemaPayload::FunArena(rec) => {
            push_u64_le(&mut out, rec.fun_id);
            push_str(&mut out, rec.dialect_tag.as_str());
            push_digest(&mut out, &rec.source_scc_hash);
            push_bytes(&mut out, rec.arena_bytes.as_slice());
        }
        SchemaPayload::Witness(rec) => {
            push_u64_le(&mut out, rec.fun_id);
            push_digest(&mut out, &rec.checker_decl_key);
            push_digest(&mut out, &rec.src_fun_hash);
            push_digest(&mut out, &rec.dst_fun_hash);
            push_bytes(&mut out, rec.witness_bytes.as_slice());
        }
        SchemaPayload::Declaration(rec) => {
            push_structured_name(&mut out, &rec.name);
            out.push(rec.role.tag_byte());
            push_digest(&mut out, &rec.decl_key);
            push_bytes(&mut out, rec.term_dag_bytes.as_slice());
            push_bytes(&mut out, rec.binder_side_table.as_slice());
            push_u64_le(&mut out, rec.body_deps.len() as u64);
            for i in 0usize..rec.body_deps.len() {
                push_u64_le(&mut out, rec.body_deps[i].callee_fun_id);
                push_digest(&mut out, &rec.body_deps[i].impl_hash);
            }
        }
        SchemaPayload::ProofSuccess(rec) => {
            push_digest(&mut out, &rec.stmt_hash);
            push_bytes(&mut out, rec.term_dag_bytes.as_slice());
            push_digest(&mut out, &rec.closure_hash);
            push_u64_le(&mut out, rec.read_set.len() as u64);
            for i in 0usize..rec.read_set.len() {
                push_read_set_entry(&mut out, &rec.read_set[i]);
            }
            push_u64_le(&mut out, rec.fired_rules.len() as u64);
            for i in 0usize..rec.fired_rules.len() {
                push_fired_rule(&mut out, &rec.fired_rules[i]);
            }
            push_u64_le(&mut out, rec.axiom_footprint.len() as u64);
            for i in 0usize..rec.axiom_footprint.len() {
                push_structured_name(&mut out, &rec.axiom_footprint[i]);
            }
            push_digest(&mut out, &rec.checker_key);
        }
        SchemaPayload::ProofFailure(rec) => {
            push_digest(&mut out, &rec.key.stmt_hash);
            push_digest(&mut out, &rec.key.tactic_hash);
            push_u64_le(&mut out, rec.key.budget_steps);
            out.push(rec.reason.tag_byte());
            push_u64_le(&mut out, rec.steps_spent);
            push_str(&mut out, rec.summary.as_str());
            push_opt_digest(&mut out, &rec.failed_subgoal_stmt);
        }
        SchemaPayload::Certificate(rec) => {
            push_digest(&mut out, &rec.cert_key.fa);
            push_digest(&mut out, &rec.cert_key.fb);
            push_digest(&mut out, &rec.cert_key.w);
            push_u64_le(&mut out, rec.cert_key.callees.len() as u64);
            for i in 0usize..rec.cert_key.callees.len() {
                push_u64_le(&mut out, rec.cert_key.callees[i].0);
                push_digest(&mut out, &rec.cert_key.callees[i].1);
            }
            push_u64_le(&mut out, rec.cert_key.inlined_callees.len() as u64);
            for i in 0usize..rec.cert_key.inlined_callees.len() {
                push_u64_le(&mut out, rec.cert_key.inlined_callees[i].0);
                push_digest(&mut out, &rec.cert_key.inlined_callees[i].1);
            }
            push_u64_le(&mut out, rec.cert_key.rules.len() as u64);
            for i in 0usize..rec.cert_key.rules.len() {
                push_digest(&mut out, &rec.cert_key.rules[i]);
            }
            push_digest(&mut out, &rec.cert_key.checker);
            push_digest(&mut out, &rec.stmt_digest);
            push_object_key(&mut out, &rec.receipt_key);
        }
        SchemaPayload::ObjectFile(rec) => {
            push_str(&mut out, rec.target_arch.as_str());
            push_u64_le(&mut out, rec.symbols.len() as u64);
            for i in 0usize..rec.symbols.len() {
                let s = &rec.symbols[i];
                push_u32_le(&mut out, s.sym_id);
                push_u64_le(&mut out, s.fun_id);
                push_str(&mut out, s.name.as_str());
                push_u64_le(&mut out, s.offset);
                push_u64_le(&mut out, s.size);
            }
            push_u64_le(&mut out, rec.relocs.len() as u64);
            for i in 0usize..rec.relocs.len() {
                let r = &rec.relocs[i];
                push_u64_le(&mut out, r.offset);
                push_u32_le(&mut out, r.sym_id);
                push_u32_le(&mut out, r.reloc_kind);
                push_i64_le(&mut out, r.addend);
            }
            push_bytes(&mut out, rec.obj_bytes.as_slice());
        }
        SchemaPayload::Image(rec) => {
            push_str(&mut out, rec.target_arch.as_str());
            push_str(&mut out, rec.entry_symbol.as_str());
            push_digest(&mut out, &rec.prog_cert.image_hash);
            push_u64_le(&mut out, rec.prog_cert.cert_keys.len() as u64);
            for i in 0usize..rec.prog_cert.cert_keys.len() {
                push_digest(&mut out, &rec.prog_cert.cert_keys[i]);
            }
            push_digest(&mut out, &rec.prog_cert.link_thm_digest);
            push_bytes(&mut out, rec.image_bytes.as_slice());
        }
        SchemaPayload::Receipt(rec) => {
            push_digest(&mut out, &rec.cache_key.unit_key);
            push_str(&mut out, rec.cache_key.checker_id.as_str());
            push_digest256(&mut out, &rec.cache_key.binary_sha256);
            push_digest256(&mut out, &rec.cache_key.policy_hash);
            push_digest(&mut out, &rec.unit_closure_hash);
            push_receipt(&mut out, &rec.receipt);
        }
    }

    out
}

/// Decodes canonical `"TLS2"` wire bytes back into a typed `SchemaPayload`, validating that its
/// header matches `expected_kind` and that zero trailing bytes remain.
pub fn decode_payload(
    expected_kind: ObjectKind,
    bytes: &[u8],
) -> (r: Result<SchemaPayload, SchemaError>) with Alloc + div
    ensures match r {
        Result::Ok(p) => p.kind() == expected_kind,
        Result::Err(_) => true,
    }
{
    if bytes.len() < 9usize {
        return Result::Err(SchemaError::Truncated);
    }
    if bytes[0usize] != SCHEMA_MAGIC[0usize]
        || bytes[1usize] != SCHEMA_MAGIC[1usize]
        || bytes[2usize] != SCHEMA_MAGIC[2usize]
        || bytes[3usize] != SCHEMA_MAGIC[3usize]
    {
        return Result::Err(SchemaError::BadMagic);
    }
    let mut pos: usize = 4usize;
    let ver = read_u32_le(bytes, &mut pos)?;
    if ver != SCHEMA_VERSION {
        return Result::Err(SchemaError::UnsupportedVersion(ver));
    }
    let kind_tag = read_u8(bytes, &mut pos)?;
    let Option::Some(found_kind) = ObjectKind::from_tag_byte(kind_tag) else {
        return Result::Err(SchemaError::UnknownTag(kind_tag));
    };
    if found_kind != expected_kind {
        return Result::Err(SchemaError::KindMismatch {
            expected: expected_kind,
            found: found_kind,
        });
    }

    let payload = match found_kind {
        ObjectKind::SourceUnit => {
            let unit_path = read_string(bytes, &mut pos)?;
            let source_bytes = read_bytes(bytes, &mut pos)?;
            let comptime_items = read_bytes(bytes, &mut pos)?;
            let dep_count = read_len_checked(bytes, &mut pos, 32usize)?;
            let mut comptime_deps = Vec::<Digest>::with_capacity(dep_count);
            for _i in 0usize..dep_count {
                comptime_deps.push(read_digest(bytes, &mut pos)?);
            }
            SchemaPayload::SourceUnit(SourceUnitRecord {
                unit_path,
                source_bytes,
                comptime_items,
                comptime_deps,
            })
        }
        ObjectKind::Interface => {
            let sub = read_u8(bytes, &mut pos)?;
            if sub == TAG_IFACE_MODEL {
                let fun_id = read_u64_le(bytes, &mut pos)?;
                let signature_hash = read_digest(bytes, &mut pos)?;
                let contracts_hash = read_digest(bytes, &mut pos)?;
                let effect_row_hash = read_digest(bytes, &mut pos)?;
                let model_type_hash = read_digest(bytes, &mut pos)?;
                let is_open_in_scope = read_bool(bytes, &mut pos)?;
                let body = read_bytes(bytes, &mut pos)?;
                SchemaPayload::Interface(InterfaceRecord::Model(ModelInterfaceRecord {
                    fun_id,
                    signature_hash,
                    contracts_hash,
                    effect_row_hash,
                    model_type_hash,
                    is_open_in_scope,
                    payload: body,
                }))
            } else if sub == TAG_IFACE_MACHINE {
                let fun_id = read_u64_le(bytes, &mut pos)?;
                let footprint_hash = read_digest(bytes, &mut pos)?;
                let conv_hash = read_digest(bytes, &mut pos)?;
                let layout_hash = read_digest(bytes, &mut pos)?;
                let contract_hash = read_digest(bytes, &mut pos)?;
                let body = read_bytes(bytes, &mut pos)?;
                SchemaPayload::Interface(InterfaceRecord::Machine(MachineInterfaceRecord {
                    fun_id,
                    footprint_hash,
                    conv_hash,
                    layout_hash,
                    contract_hash,
                    payload: body,
                }))
            } else {
                return Result::Err(SchemaError::UnknownTag(sub));
            }
        }
        ObjectKind::CoreScc => {
            let member_count = read_len_checked(bytes, &mut pos, 8usize)?;
            let mut member_fun_ids = Vec::<u64>::with_capacity(member_count);
            for _i in 0usize..member_count {
                member_fun_ids.push(read_u64_le(bytes, &mut pos)?);
            }
            let iface_count = read_len_checked(bytes, &mut pos, 40usize)?;
            let mut model_iface_deps = Vec::<(u64, Digest)>::with_capacity(iface_count);
            for _i in 0usize..iface_count {
                let fid = read_u64_le(bytes, &mut pos)?;
                let dig = read_digest(bytes, &mut pos)?;
                model_iface_deps.push((fid, dig));
            }
            let open_count = read_len_checked(bytes, &mut pos, 40usize)?;
            let mut open_callee_deps = Vec::<OpenCalleeRef>::with_capacity(open_count);
            for _i in 0usize..open_count {
                let callee_fun_id = read_u64_le(bytes, &mut pos)?;
                let impl_hash = read_digest(bytes, &mut pos)?;
                open_callee_deps.push(OpenCalleeRef { callee_fun_id, impl_hash });
            }
            let core0_bytes = read_bytes(bytes, &mut pos)?;
            SchemaPayload::Core0Scc(Core0SccRecord {
                member_fun_ids,
                model_iface_deps,
                open_callee_deps,
                core0_bytes,
            })
        }
        ObjectKind::FunArena => {
            let fun_id = read_u64_le(bytes, &mut pos)?;
            let dialect_tag = read_string(bytes, &mut pos)?;
            let source_scc_hash = read_digest(bytes, &mut pos)?;
            let arena_bytes = read_bytes(bytes, &mut pos)?;
            SchemaPayload::FunArena(FunArenaRecord {
                fun_id,
                dialect_tag,
                source_scc_hash,
                arena_bytes,
            })
        }
        ObjectKind::Witness => {
            let fun_id = read_u64_le(bytes, &mut pos)?;
            let checker_decl_key = read_digest(bytes, &mut pos)?;
            let src_fun_hash = read_digest(bytes, &mut pos)?;
            let dst_fun_hash = read_digest(bytes, &mut pos)?;
            let witness_bytes = read_bytes(bytes, &mut pos)?;
            SchemaPayload::Witness(WitnessRecord {
                fun_id,
                checker_decl_key,
                src_fun_hash,
                dst_fun_hash,
                witness_bytes,
            })
        }
        ObjectKind::Declaration => {
            let name = read_structured_name(bytes, &mut pos)?;
            let role = read_decl_role(bytes, &mut pos)?;
            let decl_key = read_digest(bytes, &mut pos)?;
            let term_dag_bytes = read_bytes(bytes, &mut pos)?;
            let binder_side_table = read_bytes(bytes, &mut pos)?;
            let bd_count = read_len_checked(bytes, &mut pos, 40usize)?;
            let mut body_deps = Vec::<BodyDepRef>::with_capacity(bd_count);
            for _i in 0usize..bd_count {
                let callee_fun_id = read_u64_le(bytes, &mut pos)?;
                let impl_hash = read_digest(bytes, &mut pos)?;
                body_deps.push(BodyDepRef { callee_fun_id, impl_hash });
            }
            SchemaPayload::Declaration(DeclarationRecord {
                name,
                role,
                decl_key,
                term_dag_bytes,
                binder_side_table,
                body_deps,
            })
        }
        ObjectKind::ProofSuccess => {
            let stmt_hash = read_digest(bytes, &mut pos)?;
            let term_dag_bytes = read_bytes(bytes, &mut pos)?;
            let closure_hash = read_digest(bytes, &mut pos)?;
            let rs_count = read_len_checked(bytes, &mut pos, 10usize)?;
            let mut read_set = Vec::<ReadSetEntry>::with_capacity(rs_count);
            for _i in 0usize..rs_count {
                read_set.push(read_read_set_entry(bytes, &mut pos)?);
            }
            let fr_count = read_len_checked(bytes, &mut pos, 41usize)?;
            let mut fired_rules = Vec::<FiredRule>::with_capacity(fr_count);
            for _i in 0usize..fr_count {
                fired_rules.push(read_fired_rule(bytes, &mut pos)?);
            }
            let ax_count = read_len_checked(bytes, &mut pos, 8usize)?;
            let mut axiom_footprint = Vec::<StructuredName>::with_capacity(ax_count);
            for _i in 0usize..ax_count {
                axiom_footprint.push(read_structured_name(bytes, &mut pos)?);
            }
            let checker_key = read_digest(bytes, &mut pos)?;
            SchemaPayload::ProofSuccess(ProofSuccessRecord {
                stmt_hash,
                term_dag_bytes,
                closure_hash,
                read_set,
                fired_rules,
                axiom_footprint,
                checker_key,
            })
        }
        ObjectKind::ProofFailure => {
            let stmt_hash = read_digest(bytes, &mut pos)?;
            let tactic_hash = read_digest(bytes, &mut pos)?;
            let budget_steps = read_u64_le(bytes, &mut pos)?;
            let reason = read_failure_reason(bytes, &mut pos)?;
            let steps_spent = read_u64_le(bytes, &mut pos)?;
            let summary = read_string(bytes, &mut pos)?;
            let failed_subgoal_stmt = read_opt_digest(bytes, &mut pos)?;
            SchemaPayload::ProofFailure(ProofFailureRecord {
                key: ProofFailureKey { stmt_hash, tactic_hash, budget_steps },
                reason,
                steps_spent,
                summary,
                failed_subgoal_stmt,
            })
        }
        ObjectKind::Certificate => {
            let fa = read_digest(bytes, &mut pos)?;
            let fb = read_digest(bytes, &mut pos)?;
            let w = read_digest(bytes, &mut pos)?;
            let callee_count = read_len_checked(bytes, &mut pos, 40usize)?;
            let mut callees = Vec::<(u64, Digest)>::with_capacity(callee_count);
            for _i in 0usize..callee_count {
                let fid = read_u64_le(bytes, &mut pos)?;
                let dig = read_digest(bytes, &mut pos)?;
                callees.push((fid, dig));
            }
            let inl_count = read_len_checked(bytes, &mut pos, 40usize)?;
            let mut inlined_callees = Vec::<(u64, Digest)>::with_capacity(inl_count);
            for _i in 0usize..inl_count {
                let fid = read_u64_le(bytes, &mut pos)?;
                let dig = read_digest(bytes, &mut pos)?;
                inlined_callees.push((fid, dig));
            }
            let rule_count = read_len_checked(bytes, &mut pos, 32usize)?;
            let mut rules = Vec::<Digest>::with_capacity(rule_count);
            for _i in 0usize..rule_count {
                rules.push(read_digest(bytes, &mut pos)?);
            }
            let checker = read_digest(bytes, &mut pos)?;
            let stmt_digest = read_digest(bytes, &mut pos)?;
            let receipt_key = read_object_key(bytes, &mut pos)?;
            SchemaPayload::Certificate(CertificateRecord {
                cert_key: CertKeyData {
                    fa,
                    fb,
                    w,
                    callees,
                    inlined_callees,
                    rules,
                    checker,
                },
                stmt_digest,
                receipt_key,
            })
        }
        ObjectKind::ObjectFile => {
            let target_arch = read_string(bytes, &mut pos)?;
            let sym_count = read_len_checked(bytes, &mut pos, 36usize)?;
            let mut symbols = Vec::<ObjSymbol>::with_capacity(sym_count);
            for _i in 0usize..sym_count {
                let sym_id = read_u32_le(bytes, &mut pos)?;
                let fun_id = read_u64_le(bytes, &mut pos)?;
                let name = read_string(bytes, &mut pos)?;
                let offset = read_u64_le(bytes, &mut pos)?;
                let size = read_u64_le(bytes, &mut pos)?;
                symbols.push(ObjSymbol { sym_id, fun_id, name, offset, size });
            }
            let reloc_count = read_len_checked(bytes, &mut pos, 24usize)?;
            let mut relocs = Vec::<ObjReloc>::with_capacity(reloc_count);
            for _i in 0usize..reloc_count {
                let offset = read_u64_le(bytes, &mut pos)?;
                let sym_id = read_u32_le(bytes, &mut pos)?;
                let reloc_kind = read_u32_le(bytes, &mut pos)?;
                let addend = read_i64_le(bytes, &mut pos)?;
                relocs.push(ObjReloc { offset, sym_id, reloc_kind, addend });
            }
            let obj_bytes = read_bytes(bytes, &mut pos)?;
            SchemaPayload::ObjectFile(ObjectFileRecord {
                target_arch,
                symbols,
                relocs,
                obj_bytes,
            })
        }
        ObjectKind::Image => {
            let target_arch = read_string(bytes, &mut pos)?;
            let entry_symbol = read_string(bytes, &mut pos)?;
            let image_hash = read_digest(bytes, &mut pos)?;
            let ck_count = read_len_checked(bytes, &mut pos, 32usize)?;
            let mut cert_keys = Vec::<Digest>::with_capacity(ck_count);
            for _i in 0usize..ck_count {
                cert_keys.push(read_digest(bytes, &mut pos)?);
            }
            let link_thm_digest = read_digest(bytes, &mut pos)?;
            let image_bytes = read_bytes(bytes, &mut pos)?;
            SchemaPayload::Image(ImageRecord {
                target_arch,
                entry_symbol,
                prog_cert: ProgCertRecord { image_hash, cert_keys, link_thm_digest },
                image_bytes,
            })
        }
        ObjectKind::Receipt => {
            let unit_key = read_digest(bytes, &mut pos)?;
            let checker_id = read_string(bytes, &mut pos)?;
            let binary_sha256 = read_digest256(bytes, &mut pos)?;
            let policy_hash = read_digest256(bytes, &mut pos)?;
            let unit_closure_hash = read_digest(bytes, &mut pos)?;
            let receipt = read_receipt(bytes, &mut pos)?;
            SchemaPayload::Receipt(ReceiptRecord {
                cache_key: ReceiptCacheKey {
                    unit_key,
                    checker_id,
                    binary_sha256,
                    policy_hash,
                },
                unit_closure_hash,
                receipt,
            })
        }
    };

    if pos != bytes.len() {
        return Result::Err(SchemaError::TrailingBytes);
    }
    Result::Ok(payload)
}

/// Computes the canonical content-addressed `ObjectKey` for `(deps, payload)` without I/O.
pub fn payload_object_key(deps: &[ObjectKey], payload: &SchemaPayload) -> (key: ObjectKey) with Alloc
    ensures key.kind == payload.kind()
{
    let bytes = encode_payload(payload);
    compute_object_key(payload.kind(), deps, bytes.as_slice())
}

// ---- Laws -------------------------------------------------------------------------------------------

/// `InterfaceKind::Model` and `InterfaceKind::Machine` always carry distinct domain-separation tags.
#[simp]
pub law interface_kind_tags_disjoint()
    ensures InterfaceKind::Model.tag_byte() != InterfaceKind::Machine.tag_byte()
    by crush([InterfaceKind::tag_byte, TAG_IFACE_MODEL, TAG_IFACE_MACHINE]);

/// Equal `ProofFailureKey`s always hash to identical digests (determinism).
pub law proof_failure_key_deterministic(a: ProofFailureKey, b: ProofFailureKey)
    requires a == b
    ensures proof_failure_key_digest_spec(a) == proof_failure_key_digest_spec(b)
    by crush([proof_failure_key_digest_spec]);

/// Certificate keys depend solely on `(fa, fb, w, callees, inlined_callees, rules, checker)`.
pub law cert_key_digest_deterministic(
    fa1: Digest,
    fa2: Digest,
    fb1: Digest,
    fb2: Digest,
    w1: Digest,
    w2: Digest,
    c1: Seq<(u64, Digest)>,
    c2: Seq<(u64, Digest)>,
    in1: Seq<(u64, Digest)>,
    in2: Seq<(u64, Digest)>,
    r1: Seq<Digest>,
    r2: Seq<Digest>,
    chk1: Digest,
    chk2: Digest,
)
    requires fa1 == fa2 && fb1 == fb2 && w1 == w2 && c1 == c2 && in1 == in2 && r1 == r2 && chk1 == chk2
    ensures cert_key_digest_spec(fa1, fb1, w1, c1, in1, r1, chk1)
        == cert_key_digest_spec(fa2, fb2, w2, c2, in2, r2, chk2)
    by crush([cert_key_digest_spec]);

/// `ReceiptCacheKey` digest is purely deterministic over `(unit_key, checker_id, binary_sha256, policy_hash)`.
pub law receipt_cache_key_deterministic(
    u1: Digest,
    u2: Digest,
    id1: Seq<u8>,
    id2: Seq<u8>,
    b1: Digest256,
    b2: Digest256,
    p1: Digest256,
    p2: Digest256,
)
    requires u1 == u2 && id1 == id2 && digest256_eq(&b1, &b2) && digest256_eq(&p1, &p2)
    ensures receipt_cache_key_digest_spec(u1, id1, b1, p1)
        == receipt_cache_key_digest_spec(u2, id2, b2, p2)
    by crush([receipt_cache_key_digest_spec, receipt_cache_key_preimage_spec, encode_digest256_spec, digest256_eq]);
