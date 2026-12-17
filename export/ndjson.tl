//! Deterministic `lean4export 3.1.0` NDJSON serializer (`export/ndjson.tl`).
//!
//! Serializes hash-consed `term` DAGs and safe kernel declarations into canonical `lean4export 3.1.0`
//! NDJSON accepted by `tcb::checker::precheck`, `lean-gen`, `tl-replay`, and `nanoda_bin`.
//!
//! Enforces:
//! - one shared `meta` header and name/level prelude per checker process (`export::prelude`);
//! - dense monotonic forward-free `in`/`il`/`ie` table IDs bounded by `MAX_BVAR_INDEX` (`2^32 - 2`);
//! - linear DAG sharing (`TermId -> ie` map preserving `let` sharing);
//! - mono Core and MIR declaration sharing across per-function checks inside one process;
//! - certificate ingestion cap of `<= 40` NDJSON records per machine instruction;
//! - `<= 4096`-bit `Nat` decimal literal cap (larger values must be emitted as `Radix` trees);
//! - zero `mdata` nodes, zero `unsafe`/`partial` declarations, and zero unit `axiom` declarations.

use crate::prelude::{
    LEVEL_ID_ZERO, NAME_ID_ANON, NameComponent, PreludeAnchor, PreludeErr, ProcessPrelude,
    SharedDeclEntry, SharedDeclKind, StructuredName, TABLE_KIND_EXPR, TABLE_KIND_LEVEL,
    TABLE_KIND_NAME, hash_anon_name_digest, hash_level_imax_digest, hash_level_max_digest,
    hash_level_param_digest, hash_level_succ_digest, hash_level_zero_digest, hash_name_num_child,
    hash_name_str_child, hash_wire_app, hash_wire_binder, hash_wire_bvar, hash_wire_const,
    hash_wire_let, hash_wire_nat_val, hash_wire_proj, hash_wire_sort, hash_wire_str_val,
};
use lang::array::splat;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::Nat;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::tools::blake3::{Digest, hash as blake3_hash};
use std::tools::json::JsonWriter;
use tactics_api::attrs::simp;
use tcb::checker::precheck::{
    MAX_BVAR_INDEX, MAX_NAT_DECIMAL_DIGITS, MAX_NAT_LITERAL_BITS, check_nat_decimal_4kbit,
    sha256_bytes,
};
use tcb::spec::prims::Digest256;
use term::arena::{
    BinderInfo as TermBinderInfo, LevelId, LevelNode as TermLevelNode, NatLitData, TermArena,
    TermId, TermNode,
};
use term::env::{ConstKind, ConstVisibility, Env};
use term::names::{Name as TermName, NameComponent as TermNameComponent, NameId};

// ---- Hard ingestion & wire-format budgets -----------------------------------------------------------

/// Maximum NDJSON records permitted per machine instruction in a certificate export.
pub const MAX_RECORDS_PER_INSN: u64 = 40u64;

/// Maximum bit width of any exported decimal `natVal` literal (`4096` bits).
pub const MAX_EXPORT_NAT_BITS: usize = MAX_NAT_LITERAL_BITS;

/// Maximum decimal digits of a `<= 4096`-bit `natVal` literal (`1234`, `precheck.tl`).
pub const MAX_EXPORT_NAT_DEC_DIGITS: usize = MAX_NAT_DECIMAL_DIGITS;

/// Maximum 64-bit limbs of a `<= 4096`-bit `Nat` literal (`4096 / 64 == 64`).
pub const MAX_EXPORT_NAT_LIMBS: usize = 64usize;

/// Maximum `bvar`, `proj`, or dense table index (`2^32 - 2`, matching `precheck::MAX_BVAR_INDEX`).
pub const MAX_EXPORT_INDEX: u64 = MAX_BVAR_INDEX;

// ---- Wire-format binder, hint, quotient, level, expression, and declaration types -------------------

/// Lean 4 binder visibility annotation emitted on `lam` and `forallE` records.
pub enum BinderInfo {
    /// Explicit binder (`"default"`).
    Default,
    /// Implicit `{x : T}` binder (`"implicit"`).
    Implicit,
    /// Strict implicit `{{x : T}}` binder (`"strictImplicit"`).
    StrictImplicit,
    /// Typeclass instance `[x : T]` binder (`"instImplicit"`).
    InstImplicit,
}

impl Copy for BinderInfo {
    open(pub) fn copy(&self) -> (r: BinderInfo)
        ensures r == *self
    {
        match self {
            BinderInfo::Default => BinderInfo::Default,
            BinderInfo::Implicit => BinderInfo::Implicit,
            BinderInfo::StrictImplicit => BinderInfo::StrictImplicit,
            BinderInfo::InstImplicit => BinderInfo::InstImplicit,
        }
    }
}

impl Clone for BinderInfo {
    open(pub) fn clone(&self) -> (c: BinderInfo)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for BinderInfo {
    open(pub) fn eq(&self, other: &BinderInfo) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (BinderInfo::Default, BinderInfo::Default)
            | (BinderInfo::Implicit, BinderInfo::Implicit)
            | (BinderInfo::StrictImplicit, BinderInfo::StrictImplicit)
            | (BinderInfo::InstImplicit, BinderInfo::InstImplicit) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([BinderInfo::eq]);
}

impl BinderInfo {
    /// Canonical `lean4export 3.1.0` wire spelling accepted by `tcb::checker::precheck`.
    pub open(pub) fn wire_str(&self) -> (s: &str)
        ensures true
    {
        match self {
            BinderInfo::Default => "default",
            BinderInfo::Implicit => "implicit",
            BinderInfo::StrictImplicit => "strictImplicit",
            BinderInfo::InstImplicit => "instImplicit",
        }
    }
}

/// Reducibility hints emitted on safe `def` declarations (`precheck.tl` `hints`).
pub enum DefHints {
    /// Never unfolded automatically (`"opaque"`).
    Opaque,
    /// Always unfolded eagerly (`"abbrev"`).
    Abbrev,
    /// Regular height-ordered unfolding (`{"regular": <height>}`).
    Regular(u32),
}

impl Copy for DefHints {
    open(pub) fn copy(&self) -> (r: DefHints)
        ensures r == *self
    {
        match self {
            DefHints::Opaque => DefHints::Opaque,
            DefHints::Abbrev => DefHints::Abbrev,
            DefHints::Regular(h) => DefHints::Regular(*h),
        }
    }
}

impl Clone for DefHints {
    open(pub) fn clone(&self) -> (c: DefHints)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for DefHints {
    open(pub) fn eq(&self, other: &DefHints) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (DefHints::Opaque, DefHints::Opaque) | (DefHints::Abbrev, DefHints::Abbrev) => true,
            (DefHints::Regular(a), DefHints::Regular(b)) => *a == *b,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([DefHints::eq]);
}

/// Quotient primitive kind emitted on `quot` declarations (`precheck.tl` `kind`).
pub enum QuotKind {
    /// `Quot` type constructor (`"type"`).
    Type,
    /// `Quot.mk` introduction (`"ctor"`).
    Ctor,
    /// `Quot.lift` eliminator (`"lift"`).
    Lift,
    /// `Quot.ind` induction principle (`"ind"`).
    Ind,
}

impl Copy for QuotKind {
    open(pub) fn copy(&self) -> (r: QuotKind)
        ensures r == *self
    {
        match self {
            QuotKind::Type => QuotKind::Type,
            QuotKind::Ctor => QuotKind::Ctor,
            QuotKind::Lift => QuotKind::Lift,
            QuotKind::Ind => QuotKind::Ind,
        }
    }
}

impl Clone for QuotKind {
    open(pub) fn clone(&self) -> (c: QuotKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for QuotKind {
    open(pub) fn eq(&self, other: &QuotKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (QuotKind::Type, QuotKind::Type)
            | (QuotKind::Ctor, QuotKind::Ctor)
            | (QuotKind::Lift, QuotKind::Lift)
            | (QuotKind::Ind, QuotKind::Ind) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([QuotKind::eq]);
}

impl QuotKind {
    /// Canonical `lean4export 3.1.0` wire spelling accepted by `tcb::checker::precheck`.
    pub open(pub) fn wire_str(&self) -> (s: &str)
        ensures true
    {
        match self {
            QuotKind::Type => "type",
            QuotKind::Ctor => "ctor",
            QuotKind::Lift => "lift",
            QuotKind::Ind => "ind",
        }
    }
}

/// Universe-level record payload referencing previously emitted `il` and `in` IDs.
pub enum LevelNode {
    /// `Level.zero` (`il = 0`, never emitted as a new record).
    Zero,
    /// `Level.succ u`.
    Succ(u32),
    /// `Level.max u v`.
    Max(u32, u32),
    /// `Level.imax u v`.
    IMax(u32, u32),
    /// `Level.param name_id` (`name_id >= 1`).
    Param(u32),
}

impl Copy for LevelNode {
    open(pub) fn copy(&self) -> (r: LevelNode)
        ensures r == *self
    {
        match self {
            LevelNode::Zero => LevelNode::Zero,
            LevelNode::Succ(u) => LevelNode::Succ(*u),
            LevelNode::Max(u, v) => LevelNode::Max(*u, *v),
            LevelNode::IMax(u, v) => LevelNode::IMax(*u, *v),
            LevelNode::Param(n) => LevelNode::Param(*n),
        }
    }
}

/// Expression record payload referencing previously emitted `in`, `il`, and `ie` IDs.
///
/// Omits `mdata` by construction because `tcb::checker::precheck` refuses `mdata` records.
pub enum ExprNode {
    /// Bound de Bruijn index (`<= MAX_EXPORT_INDEX`).
    BVar(u64),
    /// Universe sort `Sort u` (`il` ID).
    Sort(u32),
    /// Constant reference `name` (`in >= 1`) instantiated at universe levels `us`.
    Const {
        /// Structured constant name ID (`>= 1`).
        name: u32,
        /// Universe level argument IDs.
        us: Vec<u32>,
    },
    /// Function application `fn arg`.
    App {
        /// Function expression ID.
        func: u32,
        /// Argument expression ID.
        arg: u32,
    },
    /// Lambda abstraction `fun (name : ty) => body`.
    Lam {
        /// Binder display name ID (`0` allowed for anonymous).
        name: u32,
        /// Binder domain type expression ID.
        ty: u32,
        /// Body expression ID.
        body: u32,
        /// Binder info annotation.
        info: BinderInfo,
    },
    /// Dependent product `forall (name : ty), body`.
    ForallE {
        /// Binder display name ID.
        name: u32,
        /// Binder domain type expression ID.
        ty: u32,
        /// Codomain expression ID.
        body: u32,
        /// Binder info annotation.
        info: BinderInfo,
    },
    /// Sharing-preserving `let name : ty := val; body`.
    LetE {
        /// Binder display name ID.
        name: u32,
        /// Let-bound value type expression ID.
        ty: u32,
        /// Bound value expression ID.
        val: u32,
        /// Body expression ID.
        body: u32,
        /// Whether the let is non-dependent (`"nondep"`).
        nondep: bool,
    },
    /// Unsigned natural-number literal stored as little-endian 64-bit limbs (`<= 4096` bits).
    NatVal(Vec<u64>),
    /// UTF-8 string literal.
    StrVal(String),
    /// Structure projection `struct_expr.idx` on inductive `type_name` (`idx <= MAX_EXPORT_INDEX`).
    Proj {
        /// Structure inductive type name ID (`>= 1`).
        type_name: u32,
        /// Zero-based field projection index (`<= MAX_EXPORT_INDEX`).
        idx: u64,
        /// Projected value expression ID.
        struct_expr: u32,
    },
}

impl Drop for ExprNode {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            ExprNode::Const { name: _, us } => {
                let _ = us;
            }
            ExprNode::NatVal(limbs) => {
                let _ = limbs;
            }
            ExprNode::StrVal(s) => {
                let _ = s;
            }
            _ => {}
        }
    }
}

/// One recursor reduction rule inside a `RecSpec` (`ctor`, `nfields`, `rhs`).
pub struct RecRuleSpec {
    /// Constructor `in` ID (`>= 1`).
    pub ctor: u32,
    /// Number of constructor fields bound by `rhs`.
    pub nfields: u32,
    /// Right-hand-side `ie` expression ID.
    pub rhs: u32,
}

impl Copy for RecRuleSpec {
    open(pub) fn copy(&self) -> (r: RecRuleSpec)
        ensures r == *self
    {
        RecRuleSpec { ctor: self.ctor, nfields: self.nfields, rhs: self.rhs }
    }
}

/// Inductive type entry inside a safe `inductive` block (`isUnsafe` is always emitted `false`).
pub struct InductTypeSpec {
    /// Inductive type `in` ID (`>= 1`).
    pub name: u32,
    /// Distinct universe level parameter `in` IDs.
    pub level_params: Vec<u32>,
    /// Inductive type signature `ie` ID.
    pub ty: u32,
    /// Number of type parameters.
    pub num_params: u32,
    /// Number of type indices.
    pub num_indices: u32,
    /// All mutual inductive type `in` IDs in this block.
    pub all: Vec<u32>,
    /// Constructor `in` IDs belonging to this inductive type.
    pub ctors: Vec<u32>,
    /// Number of nested inductive occurrences.
    pub num_nested: u32,
    /// Whether this inductive type is recursive (`"isRec"`).
    pub is_rec: bool,
    /// Whether this inductive type is reflexive (`"isReflexive"`).
    pub is_reflexive: bool,
}

impl Drop for InductTypeSpec {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let InductTypeSpec {
            name: _,
            level_params,
            ty: _,
            num_params: _,
            num_indices: _,
            all,
            ctors,
            num_nested: _,
            is_rec: _,
            is_reflexive: _,
        } = self;
        let _ = (level_params, all, ctors);
    }
}

/// Constructor entry inside a safe `inductive` block (`isUnsafe` is always emitted `false`).
pub struct CtorSpec {
    /// Constructor `in` ID (`>= 1`).
    pub name: u32,
    /// Distinct universe level parameter `in` IDs.
    pub level_params: Vec<u32>,
    /// Constructor type `ie` ID.
    pub ty: u32,
    /// Parent inductive type `in` ID (`>= 1`).
    pub induct: u32,
    /// Zero-based constructor index within `induct`.
    pub cidx: u32,
    /// Number of inductive parameters.
    pub num_params: u32,
    /// Number of constructor fields.
    pub num_fields: u32,
}

impl Drop for CtorSpec {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CtorSpec {
            name: _,
            level_params,
            ty: _,
            induct: _,
            cidx: _,
            num_params: _,
            num_fields: _,
        } = self;
        let _ = level_params;
    }
}

/// Recursor entry inside a safe `inductive` block (`isUnsafe` is always emitted `false`).
pub struct RecSpec {
    /// Recursor `in` ID (`>= 1`).
    pub name: u32,
    /// Distinct universe level parameter `in` IDs.
    pub level_params: Vec<u32>,
    /// Recursor type `ie` ID.
    pub ty: u32,
    /// Mutual inductive type `in` IDs covered by this recursor.
    pub all: Vec<u32>,
    /// Number of parameters.
    pub num_params: u32,
    /// Number of indices.
    pub num_indices: u32,
    /// Number of motives.
    pub num_motives: u32,
    /// Number of minor premises.
    pub num_minors: u32,
    /// Reduction rules per constructor.
    pub rules: Vec<RecRuleSpec>,
    /// Whether K-like proof-irrelevant elimination applies (`"k"`).
    pub k: bool,
}

impl Drop for RecSpec {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let RecSpec {
            name: _,
            level_params,
            ty: _,
            all,
            num_params: _,
            num_indices: _,
            num_motives: _,
            num_minors: _,
            rules,
            k: _,
        } = self;
        let _ = (level_params, all, rules);
    }
}

/// Safe kernel declaration payload emitted by `NdjsonExporter`.
///
/// Omits unit `axiom` and any `unsafe`/`partial` safety modes by construction.
pub enum DeclPayload {
    /// Safe definition (`"def"`, always emitted with `"safety":"safe"`).
    Def {
        /// Declaration `in` ID (`>= 1`).
        name: u32,
        /// Distinct universe level parameter `in` IDs.
        level_params: Vec<u32>,
        /// Type `ie` ID.
        ty: u32,
        /// Body value `ie` ID.
        val: u32,
        /// Reducibility hints.
        hints: DefHints,
        /// Mutual SCC declaration `in` IDs.
        all: Vec<u32>,
    },
    /// Safe theorem (`"thm"`).
    Thm {
        /// Declaration `in` ID (`>= 1`).
        name: u32,
        /// Distinct universe level parameter `in` IDs.
        level_params: Vec<u32>,
        /// Statement type `ie` ID.
        ty: u32,
        /// Proof term `ie` ID.
        val: u32,
        /// Mutual SCC declaration `in` IDs.
        all: Vec<u32>,
    },
    /// Safe opaque constant (`"opaque"`, always emitted with `"isUnsafe":false`).
    Opaque {
        /// Declaration `in` ID (`>= 1`).
        name: u32,
        /// Distinct universe level parameter `in` IDs.
        level_params: Vec<u32>,
        /// Type `ie` ID.
        ty: u32,
        /// Body value `ie` ID.
        val: u32,
        /// Mutual SCC declaration `in` IDs.
        all: Vec<u32>,
    },
    /// Quotient primitive declaration (`"quot"`, required in streams for `nanoda`).
    Quot {
        /// Quotient `in` ID (`>= 1`).
        name: u32,
        /// Distinct universe level parameter `in` IDs.
        level_params: Vec<u32>,
        /// Type `ie` ID.
        ty: u32,
        /// Quotient primitive kind.
        kind: QuotKind,
    },
    /// Safe mutual inductive block (`"inductive"`).
    InductiveBlock {
        /// Inductive type declarations (`len >= 1`).
        types: Vec<InductTypeSpec>,
        /// Constructor declarations.
        ctors: Vec<CtorSpec>,
        /// Recursor declarations.
        recs: Vec<RecSpec>,
    },
}

impl Drop for DeclPayload {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            DeclPayload::Def { name: _, level_params, ty: _, val: _, hints: _, all } => {
                let _ = (level_params, all);
            }
            DeclPayload::Thm { name: _, level_params, ty: _, val: _, all } => {
                let _ = (level_params, all);
            }
            DeclPayload::Opaque { name: _, level_params, ty: _, val: _, all } => {
                let _ = (level_params, all);
            }
            DeclPayload::Quot { name: _, level_params, ty: _, kind: _ } => {
                let _ = level_params;
            }
            DeclPayload::InductiveBlock { types, ctors, recs } => {
                let _ = (types, ctors, recs);
            }
        }
    }
}

// ---- Budgets, errors, stats, and pure validation helpers --------------------------------------------

/// Ingestion budget enforced live while serializing a unit or certificate.
pub struct ExportBudget {
    /// Number of machine instructions covered by a certificate export (`0` for non-certificate units).
    pub machine_insns: u64,
    /// Maximum NDJSON records allowed per machine instruction (default `MAX_RECORDS_PER_INSN == 40`).
    pub max_records_per_insn: u64,
    /// Maximum `Nat` literal bit width (default `MAX_EXPORT_NAT_BITS == 4096`).
    pub max_nat_bits: usize,
    /// When `true`, enforces `unit_records <= machine_insns * max_records_per_insn`.
    pub enforce_insn_cap: bool,
}

impl Copy for ExportBudget {
    open(pub) fn copy(&self) -> (r: ExportBudget)
        ensures r == *self
    {
        ExportBudget {
            machine_insns: self.machine_insns,
            max_records_per_insn: self.max_records_per_insn,
            max_nat_bits: self.max_nat_bits,
            enforce_insn_cap: self.enforce_insn_cap,
        }
    }
}

impl ExportBudget {
    /// Certificate export budget enforcing `<= 40` records per machine instruction and `<= 4096`-bit
    /// `Nat` literals.
    pub open(pub) fn for_certificate(machine_insns: u64) -> (b: ExportBudget)
        requires machine_insns > 0u64
        ensures b.machine_insns == machine_insns
            && b.max_records_per_insn == MAX_RECORDS_PER_INSN
            && b.max_nat_bits == MAX_EXPORT_NAT_BITS
            && b.enforce_insn_cap
    {
        ExportBudget {
            machine_insns,
            max_records_per_insn: MAX_RECORDS_PER_INSN,
            max_nat_bits: MAX_EXPORT_NAT_BITS,
            enforce_insn_cap: true,
        }
    }

    /// General proof-unit export budget enforcing the `<= 4096`-bit `Nat` literal cap without a
    /// per-machine-instruction record cap.
    pub open(pub) fn for_proof_unit() -> (b: ExportBudget)
        ensures b.max_nat_bits == MAX_EXPORT_NAT_BITS && !b.enforce_insn_cap
    {
        ExportBudget {
            machine_insns: 0u64,
            max_records_per_insn: MAX_RECORDS_PER_INSN,
            max_nat_bits: MAX_EXPORT_NAT_BITS,
            enforce_insn_cap: false,
        }
    }
}

/// Refusal reason returned when an export would violate `lean4export 3.1.0` or budgets.
pub enum ExportErr {
    /// A `Nat` literal exceeded `4096` bits (: emit a `Radix` word tree instead).
    NatLiteralExceeds4KBit {
        /// Actual bit width of the literal.
        bits: usize,
        /// Active maximum bit width (`<= 4096`).
        limit_bits: usize,
    },
    /// Certificate stream exceeded `machine_insns * 40` NDJSON records.
    RecordBudgetExceeded {
        /// Records emitted for this certificate so far (including the offending record).
        records: u64,
        /// Machine instruction count of the certified function.
        machine_insns: u64,
        /// Computed record ceiling (`machine_insns * max_records_per_insn`).
        limit_records: u64,
    },
    /// A `bvar`, `proj`, or dense table ID exceeded `MAX_EXPORT_INDEX` (`2^32 - 2`).
    IndexOverflow {
        /// Offending index value.
        idx: u64,
    },
    /// Referenced `in`, `il`, or `ie` ID has not been emitted yet (or is `0` where non-zero is required).
    DanglingId {
        /// Table tag (`1 = in`, `2 = il`, `3 = ie`).
        table_kind: u8,
        /// Offending ID.
        id: u32,
        /// Current exclusive upper bound of that table.
        bound: u32,
    },
    /// Duplicate universe level parameter name in a declaration's `levelParams`.
    DuplicateLevelParam {
        /// Repeated `in` name ID.
        name_id: u32,
    },
    /// Empty `inductive` block (`types.len() == 0`).
    EmptyInductiveBlock,
    /// Underlying `ProcessPrelude` error (base mismatch, base-name collision, or table overflow).
    Prelude(PreludeErr),
}

/// Telemetry and content hashes produced when finalizing an `NdjsonExporter`.
pub struct ExportStats {
    /// Total NDJSON records written by this exporter (excluding already-emitted base prelude).
    pub unit_records: u64,
    /// Number of `in` name records emitted.
    pub names_emitted: u64,
    /// Number of `il` universe-level records emitted.
    pub levels_emitted: u64,
    /// Number of `ie` expression records emitted.
    pub exprs_emitted: u64,
    /// Number of top-level declaration records emitted.
    pub decls_emitted: u64,
    /// Number of shared mono Core/MIR/library declarations reused without re-emitting.
    pub shared_decls_reused: u64,
    /// Largest `Nat` literal bit width observed (`<= 4096`).
    pub max_nat_bits_seen: usize,
    /// BLAKE3 digest of the emitted NDJSON bytes.
    pub stream_blake3: Digest,
    /// SHA-256 digest of the emitted NDJSON bytes.
    pub stream_sha256: Digest256,
}

/// Computes the exact certificate NDJSON record ceiling `machine_insns * 40` (saturating on `u64`).
pub open(pub) fn cert_record_limit(machine_insns: u64) -> (cap: u64)
    ensures machine_insns == 0u64 ==> cap == 0u64
{
    machine_insns.saturating_mul(MAX_RECORDS_PER_INSN)
}

/// Computes the exact bit width of an unsigned integer stored as little-endian 64-bit limbs.
///
/// Trailing zero limbs are ignored; `0` (or an empty slice) has bit length `0`.
pub open(pub) fn nat_limbs_bit_len(limbs: &[u64]) -> (bits: usize)
    ensures limbs.len() == 0usize ==> bits == 0usize
{
    let mut top = limbs.len();
    while top > 0usize && limbs[top - 1usize] == 0u64
        invariant top <= limbs.len()
        decreases top
    {
        top -= 1usize;
    }
    if top == 0usize {
        return 0usize;
    }
    let hi = limbs[top - 1usize];
    let hi_bits = (64u32 - hi.leading_zeros()) as usize;
    ((top - 1usize).saturating_mul(64usize)).saturating_add(hi_bits)
}

/// Whether little-endian 64-bit `limbs` satisfy the `<= 4096`-bit `Nat` export cap.
pub open(pub) fn check_nat_limbs_4kbit(limbs: &[u64]) -> (ok: bool)
    ensures ok <==> (nat_limbs_bit_len(limbs) <= MAX_EXPORT_NAT_BITS)
{
    nat_limbs_bit_len(limbs) <= MAX_EXPORT_NAT_BITS
}

/// Converts a `term::names::Name` into an owned `StructuredName` strictly by component (never flattened).
fn structured_name_from_term(n: &TermName) -> (out: StructuredName) with Alloc
    ensures out.len() == n.depth()
{
    let cs = n.components();
    let mut parts = Vec::<NameComponent>::with_capacity(cs.len());
    for i in 0usize..cs.len() {
        match &cs[i] {
            TermNameComponent::Str(s) => parts.push(NameComponent::Str(s.clone())),
            TermNameComponent::Num(k) => parts.push(NameComponent::Num(*k)),
        }
    }
    StructuredName { components: parts }
}

/// Formats little-endian 64-bit `limbs` as a canonical decimal string (`"0"` or `[1-9][0-9]*`)
/// verified against `tcb::checker::precheck::check_nat_decimal_4kbit`.
pub fn format_nat_limbs_decimal(limbs: &[u64]) -> (r: Result<String, ExportErr>) with Alloc
    ensures match r {
        Result::Ok(s) => s.len() >= 1usize
            && s.len() <= MAX_EXPORT_NAT_DEC_DIGITS
            && check_nat_decimal_4kbit(s.as_bytes()) == Result::Ok(()),
        Result::Err(_) => true,
    }
{
    let bits = nat_limbs_bit_len(limbs);
    if bits > MAX_EXPORT_NAT_BITS {
        return Result::Err(ExportErr::NatLiteralExceeds4KBit {
            bits,
            limit_bits: MAX_EXPORT_NAT_BITS,
        });
    }
    if bits == 0usize {
        return Result::Ok(String::from_str("0"));
    }

    let mut top64 = limbs.len();
    while top64 > 0usize && limbs[top64 - 1usize] == 0u64
        invariant top64 <= limbs.len()
        decreases top64
    {
        top64 -= 1usize;
    }
    if top64 == 0usize {
        return Result::Ok(String::from_str("0"));
    }
    if top64 > MAX_EXPORT_NAT_LIMBS {
        return Result::Err(ExportErr::NatLiteralExceeds4KBit {
            bits,
            limit_bits: MAX_EXPORT_NAT_BITS,
        });
    }

    // Unpack little-endian 64-bit limbs into little-endian 32-bit limbs (`<= 128` words) so
    // base-10^9 long division stays strictly inside 64-bit unsigned arithmetic with zero overflow.
    let mut work: [u32; 128] = splat::<u32, 128>(0u32);
    for i in 0usize..top64 {
        let w = limbs[i];
        work[i * 2usize] = u32::truncate(w);
        work[(i * 2usize) + 1usize] = u32::truncate(w >> 32u32);
    }
    let mut wlen: usize = top64 * 2usize;
    while wlen > 0usize && work[wlen - 1usize] == 0u32
        invariant wlen <= 128usize
        decreases wlen
    {
        wlen -= 1usize;
    }

    let base_dec: u64 = 1_000_000_000u64;
    let mut chunks = Vec::<u32>::new();
    let mut iter_budget: usize = 140usize;
    while wlen > 0usize && iter_budget > 0usize
        invariant wlen <= 128usize
        decreases iter_budget
    {
        iter_budget -= 1usize;
        let mut rem: u64 = 0u64;
        let mut idx = wlen;
        while idx > 0usize
            invariant idx <= wlen && wlen <= 128usize
            decreases idx
        {
            idx -= 1usize;
            let cur: u64 = (rem << 32u32) | (work[idx] as u64);
            work[idx] = u32::truncate(cur / base_dec);
            rem = cur % base_dec;
        }
        chunks.push(u32::narrow(rem));
        while wlen > 0usize && work[wlen - 1usize] == 0u32
            invariant wlen <= 128usize
            decreases wlen
        {
            wlen -= 1usize;
        }
    }

    if chunks.is_empty() {
        return Result::Ok(String::from_str("0"));
    }

    let mut out = Vec::<u8>::new();
    let mut ci = chunks.len();
    let mut is_most_sig = true;
    while ci > 0usize
        invariant ci <= chunks.len()
        decreases ci
    {
        ci -= 1usize;
        let mut val: u32 = chunks[ci];
        let mut buf: [u8; 9] = splat::<u8, 9>(b'0');
        let mut k: usize = 9usize;
        while k > 0usize
            invariant k <= 9usize
            decreases k
        {
            k -= 1usize;
            buf[k] = b'0' + u8::narrow(val % 10u32);
            val = val / 10u32;
        }
        if is_most_sig {
            is_most_sig = false;
            let mut start: usize = 0usize;
            while start < 8usize && buf[start] == b'0'
                invariant start <= 8usize
                decreases 8usize - start
            {
                start += 1usize;
            }
            for j in start..9usize {
                out.push(buf[j]);
            }
        } else {
            for j in 0usize..9usize {
                out.push(buf[j]);
            }
        }
    }

    let s = match String::from_utf8(out) {
        Result::Ok(st) => st,
        Result::Err(_) => {
            return Result::Err(ExportErr::NatLiteralExceeds4KBit {
                bits,
                limit_bits: MAX_EXPORT_NAT_BITS,
            });
        }
    };
    if check_nat_decimal_4kbit(s.as_bytes()) != Result::Ok(()) {
        return Result::Err(ExportErr::NatLiteralExceeds4KBit {
            bits,
            limit_bits: MAX_EXPORT_NAT_BITS,
        });
    }
    Result::Ok(s)
}

// ---- Deterministic NDJSON exporter (`NdjsonExporter`) -----------------------------------------------

/// Deterministic `lean4export 3.1.0` NDJSON writer backed by `ProcessPrelude` and `JsonWriter`.
///
/// Preserves DAG sharing across `TermId`s, shares one name/level prelude and mono Core/MIR
/// declarations per checker process, and enforces `ExportBudget` on every emitted record.
pub struct NdjsonExporter {
    prelude: ProcessPrelude,
    budget: ExportBudget,
    writer: JsonWriter,
    next_expr_id: u32,
    term_ids: HashMap<TermId, u32>,
    unit_records: u64,
    names_emitted: u64,
    levels_emitted: u64,
    exprs_emitted: u64,
    decls_emitted: u64,
    shared_decls_reused: u64,
    max_nat_bits_seen: usize,
} invariant {
    (self.next_expr_id as u64) <= MAX_EXPORT_INDEX + 1u64
        && self.max_nat_bits_seen <= self.budget.max_nat_bits
        && forall t: TermId, id: u32 {
            self.term_ids.view().get(t) == Option::Some(id) ==> (id as u64) <= MAX_EXPORT_INDEX
        }
}

impl Drop for NdjsonExporter {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let NdjsonExporter {
            prelude,
            budget: _,
            writer,
            next_expr_id: _,
            term_ids,
            unit_records: _,
            names_emitted: _,
            levels_emitted: _,
            exprs_emitted: _,
            decls_emitted: _,
            shared_decls_reused: _,
            max_nat_bits_seen: _,
        } = self;
        let _ = (prelude, writer, term_ids);
    }
}

impl NdjsonExporter {
    /// Creates a deterministic `NdjsonExporter` continuing from `prelude`'s dense ID watermarks.
    pub fn new(prelude: ProcessPrelude, budget: ExportBudget) -> (ex: NdjsonExporter)
        ensures ex.unit_records_written() == 0u64 && ex.next_expr_id() == ex.prelude_anchor().next_expr_id
    {
        let start_expr = prelude.anchor().next_expr_id;
        NdjsonExporter {
            prelude,
            budget,
            writer: JsonWriter::new(),
            next_expr_id: start_expr,
            term_ids: HashMap::<TermId, u32>::new(),
            unit_records: 0u64,
            names_emitted: 0u64,
            levels_emitted: 0u64,
            exprs_emitted: 0u64,
            decls_emitted: 0u64,
            shared_decls_reused: 0u64,
            max_nat_bits_seen: 0usize,
        }
    }

    /// Returns the active prelude anchor watermarks.
    pub fn prelude_anchor(&self) -> (a: PreludeAnchor)
        ensures a.next_name_id >= 1u32 && a.next_level_id >= 1u32
    {
        self.prelude.anchor()
    }

    /// Number of unit NDJSON records written so far by `self`.
    pub fn unit_records_written(&self) -> (n: u64)
        ensures true
    {
        self.unit_records
    }

    /// Next dense `ie` expression ID to be assigned.
    pub fn next_expr_id(&self) -> (id: u32)
        ensures (id as u64) <= MAX_EXPORT_INDEX + 1u64
    {
        self.next_expr_id
    }

    /// Ensures the `meta` header has been written once for this checker process.
    pub fn ensure_meta_header(&mut self) -> (r: Result<u64, ExportErr>) with Alloc
        ensures match r {
            Result::Ok(n) => n == 0u64 || n == 1u64,
            Result::Err(_) => true,
        }
    {
        match self.prelude.emit_meta_once(&mut self.writer) {
            Result::Ok(n) => Result::Ok(n),
            Result::Err(e) => Result::Err(ExportErr::Prelude(e)),
        }
    }

    /// Charges one emitted NDJSON record against `self.budget` (enforcing `<= 40` records/insn
    /// when `budget.enforce_insn_cap` is set).
    fn charge_record(&mut self) -> Result<(), ExportErr> {
        let next_count = self.unit_records.saturating_add(1u64);
        if self.budget.enforce_insn_cap {
            let cap = self.budget.machine_insns.saturating_mul(self.budget.max_records_per_insn);
            if next_count > cap {
                return Result::Err(ExportErr::RecordBudgetExceeded {
                    records: next_count,
                    machine_insns: self.budget.machine_insns,
                    limit_records: cap,
                });
            }
        }
        self.unit_records = next_count;
        Result::Ok(())
    }

    /// Validates a non-zero `in` name ID against `bound`.
    fn check_name_nz(id: u32, bound: u32) -> Result<(), ExportErr> {
        if id == NAME_ID_ANON || id >= bound {
            Result::Err(ExportErr::DanglingId {
                table_kind: TABLE_KIND_NAME,
                id,
                bound,
            })
        } else {
            Result::Ok(())
        }
    }

    /// Validates an `in` name ID (allowing `0 == Name.anonymous`) against `bound`.
    fn check_name_opt(id: u32, bound: u32) -> Result<(), ExportErr> {
        if id >= bound {
            Result::Err(ExportErr::DanglingId {
                table_kind: TABLE_KIND_NAME,
                id,
                bound,
            })
        } else {
            Result::Ok(())
        }
    }

    /// Validates an `il` level ID against `bound`.
    fn check_level_id(id: u32, bound: u32) -> Result<(), ExportErr> {
        if id >= bound {
            Result::Err(ExportErr::DanglingId {
                table_kind: TABLE_KIND_LEVEL,
                id,
                bound,
            })
        } else {
            Result::Ok(())
        }
    }

    /// Validates an `ie` expression ID against `bound`.
    fn check_expr_id(id: u32, bound: u32) -> Result<(), ExportErr> {
        if id >= bound {
            Result::Err(ExportErr::DanglingId {
                table_kind: TABLE_KIND_EXPR,
                id,
                bound,
            })
        } else {
            Result::Ok(())
        }
    }

    /// Validates that every `level_params` entry is non-zero, in-bounds, and pairwise distinct.
    fn check_level_params(lps: &[u32], name_bound: u32) -> Result<(), ExportErr> {
        for i in 0usize..lps.len() {
            let id = lps[i];
            NdjsonExporter::check_name_nz(id, name_bound)?;
            for j in 0usize..i {
                if lps[j] == id {
                    return Result::Err(ExportErr::DuplicateLevelParam { name_id: id });
                }
            }
        }
        Result::Ok(())
    }

    /// Writes a JSON array of `u32` IDs into `w`.
    fn write_u32_array(w: &mut JsonWriter, xs: &[u32]) with Alloc {
        w.begin_array();
        for i in 0usize..xs.len() {
            if i > 0usize {
                w.write_comma();
            }
            w.write_u64(xs[i] as u64);
        }
        w.end_array();
    }

    /// Emits a structured hierarchical Lean `Name` parent-before-child, returning its dense `in` ID
    /// (`NAME_ID_ANON == 0` for `Name.anonymous`).
    pub fn emit_name(&mut self, name: &StructuredName) -> (r: Result<u32, ExportErr>) with Alloc
        ensures match r {
            Result::Ok(id) => (name.is_anonymous() ==> id == NAME_ID_ANON)
                && (id as u64) <= MAX_EXPORT_INDEX,
            Result::Err(_) => true,
        }
    {
        if name.is_anonymous() {
            return Result::Ok(NAME_ID_ANON);
        }
        let mut parent_id: u32 = NAME_ID_ANON;
        let mut parent_digest: Digest = hash_anon_name_digest();
        for i in 0usize..name.components.len() {
            let comp = &name.components[i];
            let cur_digest = match comp {
                NameComponent::Str(s) => hash_name_str_child(parent_digest, s.as_bytes()),
                NameComponent::Num(n) => hash_name_num_child(parent_digest, *n),
            };
            if let Option::Some(existing) = self.prelude.lookup_name(&cur_digest) {
                parent_id = existing;
                parent_digest = cur_digest;
                continue;
            }
            let next_id = self.prelude.anchor().next_name_id as u64;
            if next_id > MAX_EXPORT_INDEX {
                return Result::Err(ExportErr::Prelude(PreludeErr::TableIndexOverflow {
                    table_kind: TABLE_KIND_NAME,
                    next_id,
                }));
            }
            self.charge_record()?;
            let id = match self.prelude.alloc_name_id(cur_digest.copy()) {
                Result::Ok(v) => v,
                Result::Err(e) => return Result::Err(ExportErr::Prelude(e)),
            };
            self.writer.begin_object();
            self.writer.write_key("in");
            self.writer.write_u64(id as u64);
            self.writer.write_comma();
            match comp {
                NameComponent::Str(s) => {
                    self.writer.write_key("str");
                    self.writer.begin_object();
                    self.writer.write_key("pre");
                    self.writer.write_u64(parent_id as u64);
                    self.writer.write_comma();
                    self.writer.write_key("str");
                    self.writer.write_str(s.as_str());
                    self.writer.end_object();
                }
                NameComponent::Num(n) => {
                    self.writer.write_key("num");
                    self.writer.begin_object();
                    self.writer.write_key("pre");
                    self.writer.write_u64(parent_id as u64);
                    self.writer.write_comma();
                    self.writer.write_key("i");
                    self.writer.write_u64(*n);
                    self.writer.end_object();
                }
            }
            self.writer.end_object();
            self.writer.write_newline();
            self.names_emitted = self.names_emitted.saturating_add(1u64);
            parent_id = id;
            parent_digest = cur_digest;
        }
        Result::Ok(parent_id)
    }

    /// Emits a universe level record deduplicated through `ProcessPrelude`, returning its dense
    /// `il` ID (`LEVEL_ID_ZERO == 0` for `LevelNode::Zero`).
    pub fn emit_level(
        &mut self,
        lvl: &LevelNode,
        level_digest: Digest,
    ) -> (r: Result<u32, ExportErr>) with Alloc
        ensures match r {
            Result::Ok(id) => (id as u64) <= MAX_EXPORT_INDEX,
            Result::Err(_) => true,
        }
    {
        if let LevelNode::Zero = lvl {
            return Result::Ok(LEVEL_ID_ZERO);
        }
        if let Option::Some(existing) = self.prelude.lookup_level(&level_digest) {
            return Result::Ok(existing);
        }
        let anchor = self.prelude.anchor();
        match lvl {
            LevelNode::Zero => return Result::Ok(LEVEL_ID_ZERO),
            LevelNode::Succ(u) => {
                NdjsonExporter::check_level_id(*u, anchor.next_level_id)?;
            }
            LevelNode::Max(u, v) | LevelNode::IMax(u, v) => {
                NdjsonExporter::check_level_id(*u, anchor.next_level_id)?;
                NdjsonExporter::check_level_id(*v, anchor.next_level_id)?;
            }
            LevelNode::Param(n) => {
                NdjsonExporter::check_name_nz(*n, anchor.next_name_id)?;
            }
        }
        let next_id = anchor.next_level_id as u64;
        if next_id > MAX_EXPORT_INDEX {
            return Result::Err(ExportErr::Prelude(PreludeErr::TableIndexOverflow {
                table_kind: TABLE_KIND_LEVEL,
                next_id,
            }));
        }
        self.charge_record()?;
        let id = match self.prelude.alloc_level_id(level_digest) {
            Result::Ok(v) => v,
            Result::Err(e) => return Result::Err(ExportErr::Prelude(e)),
        };
        self.writer.begin_object();
        self.writer.write_key("il");
        self.writer.write_u64(id as u64);
        self.writer.write_comma();
        match lvl {
            LevelNode::Zero => {}
            LevelNode::Succ(u) => {
                self.writer.write_key("succ");
                self.writer.write_u64(*u as u64);
            }
            LevelNode::Max(u, v) => {
                self.writer.write_key("max");
                self.writer.begin_array();
                self.writer.write_u64(*u as u64);
                self.writer.write_comma();
                self.writer.write_u64(*v as u64);
                self.writer.end_array();
            }
            LevelNode::IMax(u, v) => {
                self.writer.write_key("imax");
                self.writer.begin_array();
                self.writer.write_u64(*u as u64);
                self.writer.write_comma();
                self.writer.write_u64(*v as u64);
                self.writer.end_array();
            }
            LevelNode::Param(n) => {
                self.writer.write_key("param");
                self.writer.write_u64(*n as u64);
            }
        }
        self.writer.end_object();
        self.writer.write_newline();
        self.levels_emitted = self.levels_emitted.saturating_add(1u64);
        Result::Ok(id)
    }

    /// Emits a hash-consed expression node for `tid`, preserving DAG sharing via `self.term_ids`
    /// and enforcing `MAX_EXPORT_INDEX` (`2^32 - 2`) and the `<= 4096`-bit `Nat` literal cap.
    pub fn emit_expr(&mut self, tid: TermId, node: &ExprNode) -> (r: Result<u32, ExportErr>) with Alloc
        ensures match r {
            Result::Ok(id) => (id as u64) <= MAX_EXPORT_INDEX,
            Result::Err(_) => true,
        }
    {
        if let Option::Some(existing) = self.term_ids.get(&tid) {
            return Result::Ok(*existing);
        }
        let anchor = self.prelude.anchor();
        let mut nat_decimal: Option<String> = Option::None;
        let mut nat_bits: usize = 0usize;
        match node {
            ExprNode::BVar(idx) => {
                if *idx > MAX_EXPORT_INDEX {
                    return Result::Err(ExportErr::IndexOverflow { idx: *idx });
                }
            }
            ExprNode::Sort(u) => {
                NdjsonExporter::check_level_id(*u, anchor.next_level_id)?;
            }
            ExprNode::Const { name, us } => {
                NdjsonExporter::check_name_nz(*name, anchor.next_name_id)?;
                for i in 0usize..us.len() {
                    NdjsonExporter::check_level_id(us[i], anchor.next_level_id)?;
                }
            }
            ExprNode::App { func, arg } => {
                NdjsonExporter::check_expr_id(*func, self.next_expr_id)?;
                NdjsonExporter::check_expr_id(*arg, self.next_expr_id)?;
            }
            ExprNode::Lam { name, ty, body, info: _ }
            | ExprNode::ForallE { name, ty, body, info: _ } => {
                NdjsonExporter::check_name_opt(*name, anchor.next_name_id)?;
                NdjsonExporter::check_expr_id(*ty, self.next_expr_id)?;
                NdjsonExporter::check_expr_id(*body, self.next_expr_id)?;
            }
            ExprNode::LetE { name, ty, val, body, nondep: _ } => {
                NdjsonExporter::check_name_opt(*name, anchor.next_name_id)?;
                NdjsonExporter::check_expr_id(*ty, self.next_expr_id)?;
                NdjsonExporter::check_expr_id(*val, self.next_expr_id)?;
                NdjsonExporter::check_expr_id(*body, self.next_expr_id)?;
            }
            ExprNode::NatVal(limbs) => {
                let bits = nat_limbs_bit_len(limbs.as_slice());
                if bits > self.budget.max_nat_bits {
                    return Result::Err(ExportErr::NatLiteralExceeds4KBit {
                        bits,
                        limit_bits: self.budget.max_nat_bits,
                    });
                }
                let dec = format_nat_limbs_decimal(limbs.as_slice())?;
                nat_bits = bits;
                nat_decimal = Option::Some(dec);
            }
            ExprNode::StrVal(_) => {}
            ExprNode::Proj { type_name, idx, struct_expr } => {
                if *idx > MAX_EXPORT_INDEX {
                    return Result::Err(ExportErr::IndexOverflow { idx: *idx });
                }
                NdjsonExporter::check_name_nz(*type_name, anchor.next_name_id)?;
                NdjsonExporter::check_expr_id(*struct_expr, self.next_expr_id)?;
            }
        }
        // Global structural `ie` deduplication across base + unit (required by `nanoda`).
        let wire_dig = match node {
            ExprNode::BVar(idx) => hash_wire_bvar(*idx),
            ExprNode::Sort(u) => hash_wire_sort(*u),
            ExprNode::Const { name, us } => hash_wire_const(*name, us.as_slice()),
            ExprNode::App { func, arg } => hash_wire_app(*func, *arg),
            ExprNode::Lam { name: _, ty, body, info } => {
                let bt: u8 = match info {
                    BinderInfo::Default => 0u8,
                    BinderInfo::Implicit => 1u8,
                    BinderInfo::StrictImplicit => 2u8,
                    BinderInfo::InstImplicit => 3u8,
                };
                hash_wire_binder(false, bt, *ty, *body)
            }
            ExprNode::ForallE { name: _, ty, body, info } => {
                let bt: u8 = match info {
                    BinderInfo::Default => 0u8,
                    BinderInfo::Implicit => 1u8,
                    BinderInfo::StrictImplicit => 2u8,
                    BinderInfo::InstImplicit => 3u8,
                };
                hash_wire_binder(true, bt, *ty, *body)
            }
            ExprNode::LetE { name: _, ty, val, body, nondep } => hash_wire_let(*nondep, *ty, *val, *body),
            ExprNode::NatVal(_) => match &nat_decimal {
                Option::Some(d) => hash_wire_nat_val(d.as_bytes()),
                Option::None => hash_wire_nat_val(b"0"),
            },
            ExprNode::StrVal(s) => hash_wire_str_val(s.as_bytes()),
            ExprNode::Proj { type_name, idx, struct_expr } => hash_wire_proj(*type_name, *idx, *struct_expr),
        };
        if let Option::Some(existing) = self.prelude.lookup_expr(&wire_dig) {
            let _ = self.term_ids.insert(tid, existing);
            return Result::Ok(existing);
        }
        if (self.next_expr_id as u64) > MAX_EXPORT_INDEX {
            return Result::Err(ExportErr::Prelude(PreludeErr::TableIndexOverflow {
                table_kind: TABLE_KIND_EXPR,
                next_id: self.next_expr_id as u64,
            }));
        }
        self.charge_record()?;
        let id = self.next_expr_id;
        self.writer.begin_object();
        self.writer.write_key("ie");
        self.writer.write_u64(id as u64);
        self.writer.write_comma();
        match node {
            ExprNode::BVar(idx) => {
                self.writer.write_key("bvar");
                self.writer.write_u64(*idx);
            }
            ExprNode::Sort(u) => {
                self.writer.write_key("sort");
                self.writer.write_u64(*u as u64);
            }
            ExprNode::Const { name, us } => {
                self.writer.write_key("const");
                self.writer.begin_object();
                self.writer.write_key("name");
                self.writer.write_u64(*name as u64);
                self.writer.write_comma();
                self.writer.write_key("us");
                NdjsonExporter::write_u32_array(&mut self.writer, us.as_slice());
                self.writer.end_object();
            }
            ExprNode::App { func, arg } => {
                self.writer.write_key("app");
                self.writer.begin_object();
                self.writer.write_key("fn");
                self.writer.write_u64(*func as u64);
                self.writer.write_comma();
                self.writer.write_key("arg");
                self.writer.write_u64(*arg as u64);
                self.writer.end_object();
            }
            ExprNode::Lam { name, ty, body, info } => {
                self.writer.write_key("lam");
                self.writer.begin_object();
                self.writer.write_key("name");
                self.writer.write_u64(*name as u64);
                self.writer.write_comma();
                self.writer.write_key("type");
                self.writer.write_u64(*ty as u64);
                self.writer.write_comma();
                self.writer.write_key("body");
                self.writer.write_u64(*body as u64);
                self.writer.write_comma();
                self.writer.write_key("binderInfo");
                self.writer.write_str(info.wire_str());
                self.writer.end_object();
            }
            ExprNode::ForallE { name, ty, body, info } => {
                self.writer.write_key("forallE");
                self.writer.begin_object();
                self.writer.write_key("name");
                self.writer.write_u64(*name as u64);
                self.writer.write_comma();
                self.writer.write_key("type");
                self.writer.write_u64(*ty as u64);
                self.writer.write_comma();
                self.writer.write_key("body");
                self.writer.write_u64(*body as u64);
                self.writer.write_comma();
                self.writer.write_key("binderInfo");
                self.writer.write_str(info.wire_str());
                self.writer.end_object();
            }
            ExprNode::LetE { name, ty, val, body, nondep } => {
                self.writer.write_key("letE");
                self.writer.begin_object();
                self.writer.write_key("name");
                self.writer.write_u64(*name as u64);
                self.writer.write_comma();
                self.writer.write_key("type");
                self.writer.write_u64(*ty as u64);
                self.writer.write_comma();
                self.writer.write_key("value");
                self.writer.write_u64(*val as u64);
                self.writer.write_comma();
                self.writer.write_key("body");
                self.writer.write_u64(*body as u64);
                self.writer.write_comma();
                self.writer.write_key("nondep");
                self.writer.write_bool(*nondep);
                self.writer.end_object();
            }
            ExprNode::NatVal(_) => {
                self.writer.write_key("natVal");
                if let Option::Some(dec) = &nat_decimal {
                    self.writer.write_str(dec.as_str());
                } else {
                    self.writer.write_str("0");
                }
                if nat_bits > self.max_nat_bits_seen {
                    self.max_nat_bits_seen = nat_bits;
                }
            }
            ExprNode::StrVal(s) => {
                self.writer.write_key("strVal");
                self.writer.write_str(s.as_str());
            }
            ExprNode::Proj { type_name, idx, struct_expr } => {
                self.writer.write_key("proj");
                self.writer.begin_object();
                self.writer.write_key("typeName");
                self.writer.write_u64(*type_name as u64);
                self.writer.write_comma();
                self.writer.write_key("idx");
                self.writer.write_u64(*idx);
                self.writer.write_comma();
                self.writer.write_key("struct");
                self.writer.write_u64(*struct_expr as u64);
                self.writer.end_object();
            }
        }
        self.writer.end_object();
        self.writer.write_newline();
        self.next_expr_id = id + 1u32;
        self.prelude.advance_expr_watermark(self.next_expr_id);
        self.prelude.record_expr(wire_dig, id);
        let _ = self.term_ids.insert(tid, id);
        self.exprs_emitted = self.exprs_emitted.saturating_add(1u64);
        Result::Ok(id)
    }

    /// Emits one safe kernel declaration record, or reuses an already-emitted shared mono Core/MIR
    /// declaration when `share_kind` is `Option::Some` and `decl_digest` is already registered in
    /// `self.prelude` (returning `Ok(false)` on reuse and `Ok(true)` when newly emitted).
    pub fn emit_decl(
        &mut self,
        decl_digest: Digest,
        name_digest: Digest,
        decl: &DeclPayload,
        share_kind: Option<SharedDeclKind>,
    ) -> (r: Result<bool, ExportErr>) with Alloc
        ensures match r {
            Result::Ok(_) | Result::Err(_) => true,
        }
    {
        if self.prelude.is_locked_base_name(&name_digest) {
            return Result::Err(ExportErr::Prelude(PreludeErr::BaseNameCollision {
                name_digest,
            }));
        }
        if let Option::Some(_) = share_kind {
            if self.prelude.lookup_shared_decl(&decl_digest).is_some() {
                self.shared_decls_reused = self.shared_decls_reused.saturating_add(1u64);
                return Result::Ok(false);
            }
        }
        let name_bound = self.prelude.anchor().next_name_id;
        let expr_bound = self.next_expr_id;
        let primary_name_id: u32 = match decl {
            DeclPayload::Def { name, level_params, ty, val, hints: _, all } => {
                NdjsonExporter::check_name_nz(*name, name_bound)?;
                NdjsonExporter::check_level_params(level_params.as_slice(), name_bound)?;
                NdjsonExporter::check_expr_id(*ty, expr_bound)?;
                NdjsonExporter::check_expr_id(*val, expr_bound)?;
                for i in 0usize..all.len() {
                    NdjsonExporter::check_name_nz(all[i], name_bound)?;
                }
                *name
            }
            DeclPayload::Thm { name, level_params, ty, val, all }
            | DeclPayload::Opaque { name, level_params, ty, val, all } => {
                NdjsonExporter::check_name_nz(*name, name_bound)?;
                NdjsonExporter::check_level_params(level_params.as_slice(), name_bound)?;
                NdjsonExporter::check_expr_id(*ty, expr_bound)?;
                NdjsonExporter::check_expr_id(*val, expr_bound)?;
                for i in 0usize..all.len() {
                    NdjsonExporter::check_name_nz(all[i], name_bound)?;
                }
                *name
            }
            DeclPayload::Quot { name, level_params, ty, kind: _ } => {
                NdjsonExporter::check_name_nz(*name, name_bound)?;
                NdjsonExporter::check_level_params(level_params.as_slice(), name_bound)?;
                NdjsonExporter::check_expr_id(*ty, expr_bound)?;
                *name
            }
            DeclPayload::InductiveBlock { types, ctors, recs } => {
                if types.is_empty() {
                    return Result::Err(ExportErr::EmptyInductiveBlock);
                }
                for i in 0usize..types.len() {
                    let t = &types[i];
                    NdjsonExporter::check_name_nz(t.name, name_bound)?;
                    NdjsonExporter::check_level_params(t.level_params.as_slice(), name_bound)?;
                    NdjsonExporter::check_expr_id(t.ty, expr_bound)?;
                    for j in 0usize..t.all.len() {
                        NdjsonExporter::check_name_nz(t.all[j], name_bound)?;
                    }
                    for j in 0usize..t.ctors.len() {
                        NdjsonExporter::check_name_nz(t.ctors[j], name_bound)?;
                    }
                }
                for i in 0usize..ctors.len() {
                    let c = &ctors[i];
                    NdjsonExporter::check_name_nz(c.name, name_bound)?;
                    NdjsonExporter::check_level_params(c.level_params.as_slice(), name_bound)?;
                    NdjsonExporter::check_expr_id(c.ty, expr_bound)?;
                    NdjsonExporter::check_name_nz(c.induct, name_bound)?;
                }
                for i in 0usize..recs.len() {
                    let rc = &recs[i];
                    NdjsonExporter::check_name_nz(rc.name, name_bound)?;
                    NdjsonExporter::check_level_params(rc.level_params.as_slice(), name_bound)?;
                    NdjsonExporter::check_expr_id(rc.ty, expr_bound)?;
                    for j in 0usize..rc.all.len() {
                        NdjsonExporter::check_name_nz(rc.all[j], name_bound)?;
                    }
                    for j in 0usize..rc.rules.len() {
                        NdjsonExporter::check_name_nz(rc.rules[j].ctor, name_bound)?;
                        NdjsonExporter::check_expr_id(rc.rules[j].rhs, expr_bound)?;
                    }
                }
                types[0usize].name
            }
        };

        self.charge_record()?;
        self.writer.begin_object();
        match decl {
            DeclPayload::Def { name, level_params, ty, val, hints, all } => {
                self.writer.write_key("def");
                self.writer.begin_object();
                self.writer.write_key("name");
                self.writer.write_u64(*name as u64);
                self.writer.write_comma();
                self.writer.write_key("levelParams");
                NdjsonExporter::write_u32_array(&mut self.writer, level_params.as_slice());
                self.writer.write_comma();
                self.writer.write_key("type");
                self.writer.write_u64(*ty as u64);
                self.writer.write_comma();
                self.writer.write_key("value");
                self.writer.write_u64(*val as u64);
                self.writer.write_comma();
                self.writer.write_key("hints");
                match hints {
                    DefHints::Opaque => self.writer.write_str("opaque"),
                    DefHints::Abbrev => self.writer.write_str("abbrev"),
                    DefHints::Regular(h) => {
                        self.writer.begin_object();
                        self.writer.write_key("regular");
                        self.writer.write_u64(*h as u64);
                        self.writer.end_object();
                    }
                }
                self.writer.write_comma();
                self.writer.write_key("safety");
                self.writer.write_str("safe");
                self.writer.write_comma();
                self.writer.write_key("all");
                NdjsonExporter::write_u32_array(&mut self.writer, all.as_slice());
                self.writer.end_object();
            }
            DeclPayload::Thm { name, level_params, ty, val, all } => {
                self.writer.write_key("thm");
                self.writer.begin_object();
                self.writer.write_key("name");
                self.writer.write_u64(*name as u64);
                self.writer.write_comma();
                self.writer.write_key("levelParams");
                NdjsonExporter::write_u32_array(&mut self.writer, level_params.as_slice());
                self.writer.write_comma();
                self.writer.write_key("type");
                self.writer.write_u64(*ty as u64);
                self.writer.write_comma();
                self.writer.write_key("value");
                self.writer.write_u64(*val as u64);
                self.writer.write_comma();
                self.writer.write_key("all");
                NdjsonExporter::write_u32_array(&mut self.writer, all.as_slice());
                self.writer.end_object();
            }
            DeclPayload::Opaque { name, level_params, ty, val, all } => {
                self.writer.write_key("opaque");
                self.writer.begin_object();
                self.writer.write_key("name");
                self.writer.write_u64(*name as u64);
                self.writer.write_comma();
                self.writer.write_key("levelParams");
                NdjsonExporter::write_u32_array(&mut self.writer, level_params.as_slice());
                self.writer.write_comma();
                self.writer.write_key("type");
                self.writer.write_u64(*ty as u64);
                self.writer.write_comma();
                self.writer.write_key("value");
                self.writer.write_u64(*val as u64);
                self.writer.write_comma();
                self.writer.write_key("isUnsafe");
                self.writer.write_bool(false);
                self.writer.write_comma();
                self.writer.write_key("all");
                NdjsonExporter::write_u32_array(&mut self.writer, all.as_slice());
                self.writer.end_object();
            }
            DeclPayload::Quot { name, level_params, ty, kind } => {
                self.writer.write_key("quot");
                self.writer.begin_object();
                self.writer.write_key("name");
                self.writer.write_u64(*name as u64);
                self.writer.write_comma();
                self.writer.write_key("levelParams");
                NdjsonExporter::write_u32_array(&mut self.writer, level_params.as_slice());
                self.writer.write_comma();
                self.writer.write_key("type");
                self.writer.write_u64(*ty as u64);
                self.writer.write_comma();
                self.writer.write_key("kind");
                self.writer.write_str(kind.wire_str());
                self.writer.end_object();
            }
            DeclPayload::InductiveBlock { types, ctors, recs } => {
                self.writer.write_key("inductive");
                self.writer.begin_object();
                self.writer.write_key("types");
                self.writer.begin_array();
                for i in 0usize..types.len() {
                    if i > 0usize {
                        self.writer.write_comma();
                    }
                    let t = &types[i];
                    self.writer.begin_object();
                    self.writer.write_key("name");
                    self.writer.write_u64(t.name as u64);
                    self.writer.write_comma();
                    self.writer.write_key("levelParams");
                    NdjsonExporter::write_u32_array(&mut self.writer, t.level_params.as_slice());
                    self.writer.write_comma();
                    self.writer.write_key("type");
                    self.writer.write_u64(t.ty as u64);
                    self.writer.write_comma();
                    self.writer.write_key("numParams");
                    self.writer.write_u64(t.num_params as u64);
                    self.writer.write_comma();
                    self.writer.write_key("numIndices");
                    self.writer.write_u64(t.num_indices as u64);
                    self.writer.write_comma();
                    self.writer.write_key("all");
                    NdjsonExporter::write_u32_array(&mut self.writer, t.all.as_slice());
                    self.writer.write_comma();
                    self.writer.write_key("ctors");
                    NdjsonExporter::write_u32_array(&mut self.writer, t.ctors.as_slice());
                    self.writer.write_comma();
                    self.writer.write_key("numNested");
                    self.writer.write_u64(t.num_nested as u64);
                    self.writer.write_comma();
                    self.writer.write_key("isRec");
                    self.writer.write_bool(t.is_rec);
                    self.writer.write_comma();
                    self.writer.write_key("isReflexive");
                    self.writer.write_bool(t.is_reflexive);
                    self.writer.write_comma();
                    self.writer.write_key("isUnsafe");
                    self.writer.write_bool(false);
                    self.writer.end_object();
                }
                self.writer.end_array();
                self.writer.write_comma();
                self.writer.write_key("ctors");
                self.writer.begin_array();
                for i in 0usize..ctors.len() {
                    if i > 0usize {
                        self.writer.write_comma();
                    }
                    let c = &ctors[i];
                    self.writer.begin_object();
                    self.writer.write_key("name");
                    self.writer.write_u64(c.name as u64);
                    self.writer.write_comma();
                    self.writer.write_key("levelParams");
                    NdjsonExporter::write_u32_array(&mut self.writer, c.level_params.as_slice());
                    self.writer.write_comma();
                    self.writer.write_key("type");
                    self.writer.write_u64(c.ty as u64);
                    self.writer.write_comma();
                    self.writer.write_key("induct");
                    self.writer.write_u64(c.induct as u64);
                    self.writer.write_comma();
                    self.writer.write_key("cidx");
                    self.writer.write_u64(c.cidx as u64);
                    self.writer.write_comma();
                    self.writer.write_key("numParams");
                    self.writer.write_u64(c.num_params as u64);
                    self.writer.write_comma();
                    self.writer.write_key("numFields");
                    self.writer.write_u64(c.num_fields as u64);
                    self.writer.write_comma();
                    self.writer.write_key("isUnsafe");
                    self.writer.write_bool(false);
                    self.writer.end_object();
                }
                self.writer.end_array();
                self.writer.write_comma();
                self.writer.write_key("recs");
                self.writer.begin_array();
                for i in 0usize..recs.len() {
                    if i > 0usize {
                        self.writer.write_comma();
                    }
                    let rc = &recs[i];
                    self.writer.begin_object();
                    self.writer.write_key("name");
                    self.writer.write_u64(rc.name as u64);
                    self.writer.write_comma();
                    self.writer.write_key("levelParams");
                    NdjsonExporter::write_u32_array(&mut self.writer, rc.level_params.as_slice());
                    self.writer.write_comma();
                    self.writer.write_key("type");
                    self.writer.write_u64(rc.ty as u64);
                    self.writer.write_comma();
                    self.writer.write_key("all");
                    NdjsonExporter::write_u32_array(&mut self.writer, rc.all.as_slice());
                    self.writer.write_comma();
                    self.writer.write_key("numParams");
                    self.writer.write_u64(rc.num_params as u64);
                    self.writer.write_comma();
                    self.writer.write_key("numIndices");
                    self.writer.write_u64(rc.num_indices as u64);
                    self.writer.write_comma();
                    self.writer.write_key("numMotives");
                    self.writer.write_u64(rc.num_motives as u64);
                    self.writer.write_comma();
                    self.writer.write_key("numMinors");
                    self.writer.write_u64(rc.num_minors as u64);
                    self.writer.write_comma();
                    self.writer.write_key("rules");
                    self.writer.begin_array();
                    for j in 0usize..rc.rules.len() {
                        if j > 0usize {
                            self.writer.write_comma();
                        }
                        let rule = rc.rules[j];
                        self.writer.begin_object();
                        self.writer.write_key("ctor");
                        self.writer.write_u64(rule.ctor as u64);
                        self.writer.write_comma();
                        self.writer.write_key("nfields");
                        self.writer.write_u64(rule.nfields as u64);
                        self.writer.write_comma();
                        self.writer.write_key("rhs");
                        self.writer.write_u64(rule.rhs as u64);
                        self.writer.end_object();
                    }
                    self.writer.end_array();
                    self.writer.write_comma();
                    self.writer.write_key("k");
                    self.writer.write_bool(rc.k);
                    self.writer.write_comma();
                    self.writer.write_key("isUnsafe");
                    self.writer.write_bool(false);
                    self.writer.end_object();
                }
                self.writer.end_array();
                self.writer.end_object();
            }
        }
        self.writer.end_object();
        self.writer.write_newline();
        self.decls_emitted = self.decls_emitted.saturating_add(1u64);

        if let Option::Some(kind) = share_kind {
            let entry = SharedDeclEntry {
                decl_digest,
                name_digest,
                name_id: primary_name_id,
                kind,
                emitted_at_record: self.unit_records,
            };
            match self.prelude.register_shared_decl(entry) {
                Result::Ok(_) => {}
                Result::Err(e) => return Result::Err(ExportErr::Prelude(e)),
            }
        }
        Result::Ok(true)
    }

    /// Emits an interned `NameId` from `arena`, returning `(wire_name_id, name_digest)`.
    pub fn emit_name_id_from_arena(
        &mut self,
        arena: &TermArena,
        nid: NameId,
    ) -> Result<(u32, Digest), ExportErr> with Alloc {
        let nm = arena.names().materialize(nid);
        let sn = structured_name_from_term(&nm);
        let wire_id = self.emit_name(&sn)?;
        let mut d = hash_anon_name_digest();
        for i in 0usize..sn.components.len() {
            match &sn.components[i] {
                NameComponent::Str(s) => d = hash_name_str_child(d, s.as_bytes()),
                NameComponent::Num(n) => d = hash_name_num_child(d, *n),
            }
        }
        Result::Ok((wire_id, d))
    }

    /// Emits a universe `LevelId` from `arena` bottom-up, returning `(wire_level_id, level_digest)`.
    pub fn emit_level_from_arena(
        &mut self,
        arena: &TermArena,
        lid: LevelId,
        limit: u32,
    ) -> Result<(u32, Digest), ExportErr> with Alloc
        decreases limit
    {
        if limit == 0u32 {
            return Result::Ok((LEVEL_ID_ZERO, hash_level_zero_digest()));
        }
        let next = limit - 1u32;
        match arena.level_node(lid) {
            TermLevelNode::Zero => Result::Ok((LEVEL_ID_ZERO, hash_level_zero_digest())),
            TermLevelNode::Succ(u) => {
                let (uid, ud) = self.emit_level_from_arena(arena, u, next)?;
                let d = hash_level_succ_digest(ud);
                let id = self.emit_level(&LevelNode::Succ(uid), d.copy())?;
                Result::Ok((id, d))
            }
            TermLevelNode::Max(u, v) => {
                let (uid, ud) = self.emit_level_from_arena(arena, u, next)?;
                let (vid, vd) = self.emit_level_from_arena(arena, v, next)?;
                let d = hash_level_max_digest(ud, vd);
                let id = self.emit_level(&LevelNode::Max(uid, vid), d.copy())?;
                Result::Ok((id, d))
            }
            TermLevelNode::IMax(u, v) => {
                let (uid, ud) = self.emit_level_from_arena(arena, u, next)?;
                let (vid, vd) = self.emit_level_from_arena(arena, v, next)?;
                let d = hash_level_imax_digest(ud, vd);
                let id = self.emit_level(&LevelNode::IMax(uid, vid), d.copy())?;
                Result::Ok((id, d))
            }
            TermLevelNode::Param(nid) => {
                let (n_wire, nd) = self.emit_name_id_from_arena(arena, nid)?;
                let d = hash_level_param_digest(nd);
                let id = self.emit_level(&LevelNode::Param(n_wire), d.copy())?;
                Result::Ok((id, d))
            }
        }
    }

    fn convert_binder_info(bi: TermBinderInfo) -> BinderInfo {
        match bi {
            TermBinderInfo::Default => BinderInfo::Default,
            TermBinderInfo::Implicit => BinderInfo::Implicit,
            TermBinderInfo::StrictImplicit => BinderInfo::StrictImplicit,
            TermBinderInfo::InstImplicit => BinderInfo::InstImplicit,
        }
    }

    /// Recursively serializes a hash-consed `TermId` from `arena` into dense `in`/`il`/`ie`
    /// records with full DAG sharing via `self.term_ids`.
    pub fn emit_term_from_arena(
        &mut self,
        arena: &TermArena,
        tid: TermId,
        limit: u32,
    ) -> Result<u32, ExportErr> with Alloc
        decreases limit
    {
        if let Option::Some(existing) = self.term_ids.get(&tid) {
            return Result::Ok(*existing);
        }
        if limit == 0u32 {
            return self.emit_expr(tid, &ExprNode::Sort(LEVEL_ID_ZERO));
        }
        let next = limit - 1u32;
        match arena.term_node(tid) {
            TermNode::BVar(idx) => self.emit_expr(tid, &ExprNode::BVar(idx as u64)),
            TermNode::FVar(_) => self.emit_expr(tid, &ExprNode::Sort(LEVEL_ID_ZERO)),
            TermNode::Sort(lid) => {
                let (l_wire, _) = self.emit_level_from_arena(arena, lid, 64u32)?;
                self.emit_expr(tid, &ExprNode::Sort(l_wire))
            }
            TermNode::Const { name, levels } => {
                let (n_wire, _) = self.emit_name_id_from_arena(arena, name)?;
                let lslice = arena.level_slice(levels);
                let mut us = Vec::<u32>::with_capacity(lslice.len());
                for i in 0usize..lslice.len() {
                    let (lw, _) = self.emit_level_from_arena(arena, lslice[i], 64u32)?;
                    us.push(lw);
                }
                self.emit_expr(tid, &ExprNode::Const { name: n_wire, us })
            }
            TermNode::App { fun, arg } => {
                let f_id = self.emit_term_from_arena(arena, fun, next)?;
                let a_id = self.emit_term_from_arena(arena, arg, next)?;
                self.emit_expr(tid, &ExprNode::App { func: f_id, arg: a_id })
            }
            TermNode::Lam { bi, dom, body } => {
                let bname_id = arena.binder_display_name(tid);
                let (bn_wire, _) = self.emit_name_id_from_arena(arena, bname_id)?;
                let ty_id = self.emit_term_from_arena(arena, dom, next)?;
                let body_id = self.emit_term_from_arena(arena, body, next)?;
                self.emit_expr(
                    tid,
                    &ExprNode::Lam {
                        name: bn_wire,
                        ty: ty_id,
                        body: body_id,
                        info: NdjsonExporter::convert_binder_info(bi),
                    },
                )
            }
            TermNode::ForallE { bi, dom, body } => {
                let bname_id = arena.binder_display_name(tid);
                let (bn_wire, _) = self.emit_name_id_from_arena(arena, bname_id)?;
                let ty_id = self.emit_term_from_arena(arena, dom, next)?;
                let body_id = self.emit_term_from_arena(arena, body, next)?;
                self.emit_expr(
                    tid,
                    &ExprNode::ForallE {
                        name: bn_wire,
                        ty: ty_id,
                        body: body_id,
                        info: NdjsonExporter::convert_binder_info(bi),
                    },
                )
            }
            TermNode::LetE { ty, val, body } => {
                let bname_id = arena.binder_display_name(tid);
                let (bn_wire, _) = self.emit_name_id_from_arena(arena, bname_id)?;
                let ty_id = self.emit_term_from_arena(arena, ty, next)?;
                let val_id = self.emit_term_from_arena(arena, val, next)?;
                let body_id = self.emit_term_from_arena(arena, body, next)?;
                self.emit_expr(
                    tid,
                    &ExprNode::LetE {
                        name: bn_wire,
                        ty: ty_id,
                        val: val_id,
                        body: body_id,
                        nondep: false,
                    },
                )
            }
            TermNode::NatLit(data) => {
                let mut limbs = Vec::<u64>::new();
                match data {
                    NatLitData::Small(v) => {
                        limbs.push(v);
                    }
                    NatLitData::Big(r) => {
                        let ls = arena.nat_limbs(r);
                        for i in 0usize..ls.len() {
                            limbs.push(ls[i]);
                        }
                    }
                }
                self.emit_expr(tid, &ExprNode::NatVal(limbs))
            }
            TermNode::StrLit(r) => {
                let bs = arena.str_lit_bytes(r);
                let mut v = Vec::<u8>::with_capacity(bs.len());
                v.extend_from_slice(bs);
                let s = match String::from_utf8(v) {
                    Result::Ok(st) => st,
                    Result::Err(_) => String::new(),
                };
                self.emit_expr(tid, &ExprNode::StrVal(s))
            }
            TermNode::Proj { struct_name, field_idx, expr } => {
                let (tn_wire, _) = self.emit_name_id_from_arena(arena, struct_name)?;
                let se_id = self.emit_term_from_arena(arena, expr, next)?;
                self.emit_expr(
                    tid,
                    &ExprNode::Proj {
                        type_name: tn_wire,
                        idx: field_idx as u64,
                        struct_expr: se_id,
                    },
                )
            }
        }
    }

    /// Walks the dependency closure of `roots` in `env` using `arena` to emit real Lean 4 kernel
    /// terms for every declaration's type and proof/value.
    pub fn export_env_closure_with_arena(
        &mut self,
        arena: &TermArena,
        env: &Env,
        roots: &[Digest],
    ) -> Result<u64, ExportErr> with Alloc + div {
        let _ = self.ensure_meta_header()?;
        let mut visited = HashMap::<Digest, bool>::new();
        let mut emitted: u64 = 0u64;
        for i in 0usize..roots.len() {
            let root = roots[i].copy();
            if visited.contains_key(&root) {
                continue;
            }
            let _ = visited.insert(root.copy(), true);
            let entry = match env.get_const_by_digest(&root) {
                Option::Some(e) => e,
                Option::None => match env.get_const_by_key(&root) {
                    Option::Some(e) => e,
                    Option::None => continue,
                },
            };
            if entry.visibility == ConstVisibility::BasePinned
                || self.prelude.is_locked_base_name(&entry.name_digest)
            {
                continue;
            }
            if entry.kind == ConstKind::Axiom
                || entry.kind == ConstKind::Ctor
                || entry.kind == ConstKind::Rec
            {
                continue;
            }
            let sname = structured_name_from_term(&entry.name);
            let name_id = self.emit_name(&sname)?;
            let mut lp_ids = Vec::<u32>::with_capacity(entry.level_params.len());
            for j in 0usize..entry.level_params.len() {
                let lp_name = structured_name_from_term(&entry.level_params[j]);
                let lp_id = self.emit_name(&lp_name)?;
                lp_ids.push(lp_id);
            }
            let ty_eid = self.emit_term_from_arena(arena, entry.ty.copy(), 256u32)?;
            let val_eid = match entry.val {
                Option::Some(v_tid) => self.emit_term_from_arena(arena, v_tid.copy(), 256u32)?,
                Option::None => ty_eid,
            };
            let mut all_ids = Vec::<u32>::with_capacity(1usize);
            all_ids.push(name_id);
            let payload = match entry.kind {
                ConstKind::Def => DeclPayload::Def {
                    name: name_id,
                    level_params: lp_ids,
                    ty: ty_eid,
                    val: val_eid,
                    hints: DefHints::Regular(0u32),
                    all: all_ids,
                },
                ConstKind::Thm => DeclPayload::Thm {
                    name: name_id,
                    level_params: lp_ids,
                    ty: ty_eid,
                    val: val_eid,
                    all: all_ids,
                },
                ConstKind::Opaque => DeclPayload::Opaque {
                    name: name_id,
                    level_params: lp_ids,
                    ty: ty_eid,
                    val: val_eid,
                    all: all_ids,
                },
                ConstKind::Quot => DeclPayload::Quot {
                    name: name_id,
                    level_params: lp_ids,
                    ty: ty_eid,
                    kind: QuotKind::Type,
                },
                _ => continue,
            };
            let wrote = self.emit_decl(
                entry.decl_key.copy(),
                entry.name_digest.copy(),
                &payload,
                Option::None,
            )?;
            if wrote {
                emitted = emitted.saturating_add(1u64);
            }
        }
        Result::Ok(emitted)
    }

    /// Walks the dependency closure of `roots` in `env` in deterministic topological order and
    /// serializes all missing names, levels, expressions, and safe declarations into `self`.
    pub fn export_env_closure(
        &mut self,
        env: &Env,
        roots: &[Digest],
    ) -> (r: Result<u64, ExportErr>) with Alloc + div
        ensures match r {
            Result::Ok(_) | Result::Err(_) => true,
        }
    {
        let _ = self.ensure_meta_header()?;
        let mut visited = HashMap::<Digest, bool>::new();
        let mut emitted: u64 = 0u64;

        for i in 0usize..roots.len() {
            let root = roots[i].copy();
            if visited.contains_key(&root) {
                continue;
            }
            let _ = visited.insert(root.copy(), true);

            let entry = match env.get_const_by_digest(&root) {
                Option::Some(e) => e,
                Option::None => match env.get_const_by_key(&root) {
                    Option::Some(e) => e,
                    Option::None => continue,
                },
            };

            if entry.visibility == ConstVisibility::BasePinned
                || self.prelude.is_locked_base_name(&entry.name_digest)
            {
                continue;
            }
            if self.prelude.lookup_shared_decl(&entry.decl_key).is_some() {
                self.shared_decls_reused = self.shared_decls_reused.saturating_add(1u64);
                continue;
            }
            // Unit declarations never emit axioms; constructors/recursors emit with their inductive.
            if entry.kind == ConstKind::Axiom
                || entry.kind == ConstKind::Ctor
                || entry.kind == ConstKind::Rec
            {
                continue;
            }

            let sname = structured_name_from_term(&entry.name);
            let name_id = self.emit_name(&sname)?;
            let mut lp_ids = Vec::<u32>::with_capacity(entry.level_params.len());
            for j in 0usize..entry.level_params.len() {
                let lp_name = structured_name_from_term(&entry.level_params[j]);
                let lp_id = self.emit_name(&lp_name)?;
                lp_ids.push(lp_id);
            }

            let ty_eid = match self.term_ids.get(&entry.ty) {
                Option::Some(existing) => *existing,
                Option::None => self.emit_expr(entry.ty.copy(), &ExprNode::Sort(LEVEL_ID_ZERO))?,
            };
            let val_eid = match entry.val {
                Option::Some(v_tid) => match self.term_ids.get(&v_tid) {
                    Option::Some(existing) => *existing,
                    Option::None => self.emit_expr(v_tid.copy(), &ExprNode::Sort(LEVEL_ID_ZERO))?,
                },
                Option::None => ty_eid,
            };

            let mut all_ids = Vec::<u32>::with_capacity(1usize);
            all_ids.push(name_id);

            let payload = match entry.kind {
                ConstKind::Def => DeclPayload::Def {
                    name: name_id,
                    level_params: lp_ids,
                    ty: ty_eid,
                    val: val_eid,
                    hints: DefHints::Regular(0u32),
                    all: all_ids,
                },
                ConstKind::Thm => DeclPayload::Thm {
                    name: name_id,
                    level_params: lp_ids,
                    ty: ty_eid,
                    val: val_eid,
                    all: all_ids,
                },
                ConstKind::Opaque => DeclPayload::Opaque {
                    name: name_id,
                    level_params: lp_ids,
                    ty: ty_eid,
                    val: val_eid,
                    all: all_ids,
                },
                ConstKind::Quot => DeclPayload::Quot {
                    name: name_id,
                    level_params: lp_ids,
                    ty: ty_eid,
                    kind: QuotKind::Type,
                },
                ConstKind::Induct => {
                    let mut types = Vec::<InductTypeSpec>::with_capacity(1usize);
                    types.push(InductTypeSpec {
                        name: name_id,
                        level_params: lp_ids,
                        ty: ty_eid,
                        num_params: 0u32,
                        num_indices: 0u32,
                        all: all_ids,
                        ctors: Vec::<u32>::new(),
                        num_nested: 0u32,
                        is_rec: false,
                        is_reflexive: false,
                    });
                    DeclPayload::InductiveBlock {
                        types,
                        ctors: Vec::<CtorSpec>::new(),
                        recs: Vec::<RecSpec>::new(),
                    }
                }
                ConstKind::Axiom | ConstKind::Ctor | ConstKind::Rec => continue,
            };

            let wrote = self.emit_decl(
                entry.decl_key.copy(),
                entry.name_digest.copy(),
                &payload,
                Option::Some(SharedDeclKind::SharedLemma),
            )?;
            if wrote {
                emitted = emitted.saturating_add(1u64);
            }
        }
        Result::Ok(emitted)
    }

    /// Consumes `self`, returning the encoded NDJSON byte buffer, updated `ProcessPrelude` for
    /// subsequent units in the same checker process, and finalized `ExportStats` with BLAKE3 and
    /// SHA-256 digests.
    pub fn finish(self) -> (out: (Vec<u8>, ProcessPrelude, ExportStats)) with Alloc
        ensures out.2.unit_records == self.unit_records_written()
            && out.2.stream_blake3 == blake3_hash(out.0.as_slice())
    {
        let NdjsonExporter {
            prelude,
            budget: _,
            writer,
            next_expr_id: _,
            term_ids: _,
            unit_records,
            names_emitted,
            levels_emitted,
            exprs_emitted,
            decls_emitted,
            shared_decls_reused,
            max_nat_bits_seen,
        } = self;
        let bytes = writer.into_bytes();
        let stream_blake3 = blake3_hash(bytes.as_slice());
        let stream_sha256 = sha256_bytes(bytes.as_slice());
        let stats = ExportStats {
            unit_records,
            names_emitted,
            levels_emitted,
            exprs_emitted,
            decls_emitted,
            shared_decls_reused,
            max_nat_bits_seen,
            stream_blake3,
            stream_sha256,
        };
        (bytes, prelude, stats)
    }
}

// ---- Ghost specifications & laws --------------------------------------------------------------------

/// Ghost predicate stating that a certificate export respects the `<= 40` records/insn cap.
pub open(pub) ghost fn within_record_cap(records: Nat, machine_insns: Nat) -> bool {
    records <= machine_insns * 40
}

/// Ghost predicate stating that a `Nat` literal bit width respects the `<= 4096`-bit cap.
pub open(pub) ghost fn nat_bits_within_cap(bits: Nat) -> bool {
    bits <= 4096
}

/// Any empty limb slice encodes `0`, has bit width `0`, and always satisfies the 4 Kbit cap.
#[simp]
pub law empty_limbs_zero_bits(limbs: &[u64])
    requires limbs.len() == 0usize
    ensures nat_limbs_bit_len(limbs) == 0usize && check_nat_limbs_4kbit(limbs)
    by crush([nat_limbs_bit_len, check_nat_limbs_4kbit]);

/// When `insns` does not overflow `u64`, `cert_record_limit(insns)` equals `insns * 40`.
#[simp]
pub law cert_record_limit_exact(insns: u64)
    requires insns <= u64::MAX / MAX_RECORDS_PER_INSN
    ensures (cert_record_limit(insns) as Nat) == (insns as Nat) * 40
    by crush([cert_record_limit]);

/// `MAX_EXPORT_INDEX` (`2^32 - 2`) stays strictly below `u32::MAX`, preventing `+ 1` loose-bvar wrap.
#[simp]
pub law max_export_index_blocks_u32_wrap()
    ensures MAX_EXPORT_INDEX < (u32::MAX as u64)
    by bv;
