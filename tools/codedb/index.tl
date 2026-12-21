//! Whole-program SQLite + FTS5 code database indexer over `compiler/query` (`tools/codedb/index.tl`).
//!
//! L9 userland code database indexer:
//! - Queries `compiler::query::graph::CallGraphView` + `HirView` + `Core0View` + `ModelView` +
//!   `AttrView` directly through `tools::query::tests::Queries` — **zero dropped calls** (a
//!   separate syntactic scanner would miss method/trait/closure/drop/handler calls).
//! - Indexes every module, item, directed call edge (direct exec, tail call, `FnRef`, extern,
//!   `#[ext_op]`, drop glue, handler dispatch, ghost call, law hint `f::body`, comptime call),
//!   type-use edge, topological SCC, and checker-attributed obligation into a deterministic
//!   `CodeDbSnapshot` and persists it to SQLite + FTS5 (`build/code.db`).
//! - Serves all six structural navigation queries directly over the compiler's own graph:
//!   `--map`, `--sym`, `--callers`, `--callees`, `--path`, and `--type-users`, plus full-text
//!   FTS5 symbol search.

use compiler::driver::leaves::LeafCheckerStatus;
use compiler::front::hir::{HirMode, OpenScope, Visibility};
use compiler::model::shape::SccRecKind;
use compiler::query::core::{Core0View, CoreCalleeKind};
use compiler::query::graph::{
    CallEdge, CallGraphView, CallSiteKind, SccId, TypeUseEdge, TypeUseKind,
    call_graph_covers_core_direct_calls_spec,
};
use compiler::query::hir::{HirItemViewKind, ItemId, QueryModId};
use door::types::{Digest, FunId, ObLabel, SourceSpan};
use ir::dialect::Pt;
use lang::bool::bool;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u16, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::Steps;
use std::fmt::Display;
use std::os::io::OsError;
use tactics_api::attrs::simp;
use term::names::{Name, NameComponent};
use tools::query::tests::Queries;

// ---- SQLite + FTS5 Schema Constants -----------------------------------------------------------------

/// Current SQLite code-database schema version (`1`).
pub const CODEDB_SCHEMA_VERSION: u16 = 1u16;

/// Complete SQLite + FTS5 DDL initializing `meta`, `modules`, `items`, `call_edges`,
/// `type_uses`, `sccs`, `obligations`, and `items_fts` (`build/code.db`).
pub const CODEDB_SCHEMA_SQL: &'static str = r#"CREATE TABLE IF NOT EXISTS meta (key TEXT PRIMARY KEY, value TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS modules (mod_id INTEGER PRIMARY KEY, crate_name TEXT NOT NULL, parent_mod INTEGER, path TEXT NOT NULL, item_count INTEGER NOT NULL);
CREATE TABLE IF NOT EXISTS items (item_id INTEGER PRIMARY KEY, crate_name TEXT NOT NULL, mod_id INTEGER NOT NULL, path TEXT NOT NULL, kind TEXT NOT NULL, is_ghost INTEGER NOT NULL, is_open_exec INTEGER NOT NULL, scc_id INTEGER, is_recursive INTEGER NOT NULL, line INTEGER NOT NULL, col INTEGER NOT NULL, core_insts INTEGER NOT NULL, ob_count INTEGER NOT NULL);
CREATE TABLE IF NOT EXISTS call_edges (caller INTEGER NOT NULL, callee INTEGER NOT NULL, kind_tag INTEGER NOT NULL, is_body_dep INTEGER NOT NULL, core_blk INTEGER, core_at INTEGER, line INTEGER NOT NULL, col INTEGER NOT NULL);
CREATE TABLE IF NOT EXISTS type_uses (user_item INTEGER NOT NULL, used_type INTEGER NOT NULL, kind TEXT NOT NULL, line INTEGER NOT NULL, col INTEGER NOT NULL);
CREATE TABLE IF NOT EXISTS sccs (scc_id INTEGER PRIMARY KEY, is_ghost INTEGER NOT NULL, member_count INTEGER NOT NULL, is_recursive INTEGER NOT NULL);
CREATE TABLE IF NOT EXISTS obligations (owner_item INTEGER NOT NULL, label TEXT NOT NULL, status TEXT NOT NULL, is_conditional INTEGER NOT NULL, is_body_dep INTEGER NOT NULL, line INTEGER NOT NULL, col INTEGER NOT NULL);
CREATE VIRTUAL TABLE IF NOT EXISTS items_fts USING fts5(path, crate_name, kind, content='items', content_rowid='item_id');"#;

// ---- Normalized Code DB Row Records -----------------------------------------------------------------

/// Indexed module row (`modules` table, powers `codedb --map`).
pub struct CodeDbModRow {
    /// Stable module handle.
    pub mod_id: QueryModId,
    /// Owning crate name.
    pub crate_name: String,
    /// Optional parent module (`Option::None` for crate root).
    pub parent_mod: Option<QueryModId>,
    /// Canonical module path.
    pub path: Name,
    /// Number of direct items declared in this module.
    pub item_count: usize,
    /// Declaration source span.
    pub span: SourceSpan,
}

impl Drop for CodeDbModRow {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CodeDbModRow { mod_id: _, crate_name, parent_mod: _, path, item_count: _, span: _ } =
            self;
        let _ = (crate_name, path);
    }
}

/// Indexed resolved symbol row (`items` + `items_fts` tables, powers `codedb --sym` & `--map`).
pub struct CodeDbItemRow {
    /// Stable item identifier (`ItemId`).
    pub item_id: ItemId,
    /// Owning crate name.
    pub crate_name: String,
    /// Enclosing module handle.
    pub mod_id: QueryModId,
    /// Canonical structured item path (`crate::mod::name`).
    pub path: Name,
    /// Coarse item kind (`Fn`, `Law`, `Struct`, `Enum`, `Effect`, `Trait`, `Impl`, ..).
    pub kind: HirItemViewKind,
    /// Evaluation mode (`Exec` vs `Ghost`).
    pub mode: HirMode,
    /// Visibility (`Private`, `Crate`, `Pub`).
    pub vis: Visibility,
    /// Body-unfolding transparency scope.
    pub open_scope: OpenScope,
    /// True iff `is_open_exec_fn()` (tracks `open_fns` surface in views).
    pub is_open_exec: bool,
    /// Optional Core₀ `FunId` if this item elaborates to an executable Core₀ function.
    pub fun_id: Option<FunId>,
    /// Core₀ straight-line instruction count (`0` for non-Core items).
    pub core_inst_count: usize,
    /// Number of obligations owned by this item.
    pub ob_count: usize,
    /// Bottom-up topological SCC containing this item, if any.
    pub scc_id: Option<SccId>,
    /// True iff `item_id` participates in a self-recursive or mutually recursive SCC.
    pub is_recursive: bool,
    /// Source declaration span.
    pub span: SourceSpan,
}

impl Drop for CodeDbItemRow {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CodeDbItemRow {
            item_id: _,
            crate_name,
            mod_id: _,
            path,
            kind: _,
            mode: _,
            vis: _,
            open_scope: _,
            is_open_exec: _,
            fun_id: _,
            core_inst_count: _,
            ob_count: _,
            scc_id: _,
            is_recursive: _,
            span: _,
        } = self;
        let _ = (crate_name, path);
    }
}

/// Indexed directed call edge row (`call_edges` table, powers `--callers`, `--callees`, `--path`).
///
/// Mirrors `compiler::query::graph::CallEdge` 1-to-1 so zero compiler-visible calls are dropped.
pub struct CodeDbCallRow {
    /// Calling item.
    pub caller: ItemId,
    /// Called item.
    pub callee: ItemId,
    /// Exact semantic origin (`DirectExec`, `TailCallExec`, `IndirectFnRef`, `ExternCall`,
    /// `ExtOpCall`, `DropGlue`, `HandlerDispatch`, `GhostCall`, `LawHintRef`, `ComptimeCall`).
    pub kind: CallSiteKind,
    /// Core₀ program point `Pt { blk, at }` when backed by `Core0View`.
    pub core_pt: Option<Pt>,
    /// Source span of the call or hint site.
    pub span: SourceSpan,
    /// True when this edge unfolds `callee`'s closed body via `f::body`.
    pub is_body_dep: bool,
}

impl Copy for CodeDbCallRow {
    open(pub) fn copy(&self) -> (r: CodeDbCallRow)
        ensures r == *self
    {
        CodeDbCallRow {
            caller: self.caller,
            callee: self.callee,
            kind: self.kind,
            core_pt: self.core_pt.copy(),
            span: self.span.copy(),
            is_body_dep: self.is_body_dep,
        }
    }
}

impl Clone for CodeDbCallRow {
    open(pub) fn clone(&self) -> (c: CodeDbCallRow)
        ensures c == *self
    {
        self.copy()
    }
}

impl CodeDbCallRow {
    /// Losslessly projects a `compiler::query::graph::CallEdge` into a `CodeDbCallRow`.
    pub open(pub) fn from_call_edge(edge: CallEdge) -> (row: CodeDbCallRow)
        ensures row.caller == edge.caller
            && row.callee == edge.callee
            && row.kind == edge.kind
            && row.core_pt == edge.core_pt
            && row.span == edge.span
            && row.is_body_dep == edge.is_body_dep
    {
        CodeDbCallRow {
            caller: edge.caller,
            callee: edge.callee,
            kind: edge.kind,
            core_pt: edge.core_pt,
            span: edge.span,
            is_body_dep: edge.is_body_dep,
        }
    }
}

/// Indexed nominal type-user row (`type_uses` table, powers `codedb --type-users`).
pub struct CodeDbTypeUseRow {
    /// Item referencing `used_type`.
    pub user: ItemId,
    /// Referenced nominal type (`struct`, `enum`, `effect`, `trait`, `type`).
    pub used_type: ItemId,
    /// Semantic role of the type reference.
    pub kind: TypeUseKind,
    /// Source span of the type usage.
    pub span: SourceSpan,
}

impl Copy for CodeDbTypeUseRow {
    open(pub) fn copy(&self) -> (r: CodeDbTypeUseRow)
        ensures r == *self
    {
        CodeDbTypeUseRow {
            user: self.user,
            used_type: self.used_type,
            kind: self.kind,
            span: self.span.copy(),
        }
    }
}

impl Clone for CodeDbTypeUseRow {
    open(pub) fn clone(&self) -> (c: CodeDbTypeUseRow)
        ensures c == *self
    {
        self.copy()
    }
}

impl CodeDbTypeUseRow {
    /// Losslessly projects a `compiler::query::graph::TypeUseEdge` into a `CodeDbTypeUseRow`.
    pub open(pub) fn from_type_use_edge(edge: TypeUseEdge) -> (row: CodeDbTypeUseRow)
        ensures row.user == edge.user
            && row.used_type == edge.used_type
            && row.kind == edge.kind
            && row.span == edge.span
    {
        CodeDbTypeUseRow {
            user: edge.user,
            used_type: edge.used_type,
            kind: edge.kind,
            span: edge.span,
        }
    }
}

/// Indexed topological SCC row (`sccs` table).
pub struct CodeDbSccRow {
    /// Bottom-up topological SCC ordinal (`0` = leaf SCC).
    pub scc_id: SccId,
    /// Recursion classification (`NonRecursive`, `SelfRecursive`, `MutualRecursive`).
    pub rec_kind: SccRecKind,
    /// True for ghost SCCs, false for exec SCCs.
    pub is_ghost_scc: bool,
    /// Member items in canonical ascending `ItemId` order.
    pub members: Vec<ItemId>,
    /// Outgoing dependency SCC ordinals (`< scc_id`).
    pub dep_sccs: Vec<SccId>,
}

impl Drop for CodeDbSccRow {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CodeDbSccRow { scc_id: _, rec_kind: _, is_ghost_scc: _, members, dep_sccs } = self;
        let _ = (members, dep_sccs);
    }
}

/// Indexed obligation row (`obligations` table) carrying exact checker status (never `"verified"`).
pub struct CodeDbObRow {
    /// Owning item.
    pub owner_item: ItemId,
    /// Anchor-based `ObLabel` (zero `#k` positional ordinals).
    pub label: ObLabel,
    /// Exact outcome or last-vouching checker status.
    pub status: LeafCheckerStatus,
    /// True iff this obligation belongs to a conditional law.
    pub is_conditional: bool,
    /// True iff this obligation belongs to a `[f::body]`-dependent law.
    pub is_body_dep: bool,
    /// Source span of the obligation.
    pub span: SourceSpan,
}

impl Drop for CodeDbObRow {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CodeDbObRow {
            owner_item: _,
            label,
            status: _,
            is_conditional: _,
            is_body_dep: _,
            span: _,
        } = self;
        let _ = label;
    }
}

/// Complete whole-program snapshot indexed directly from `tools::query::tests::Queries`.
pub struct CodeDbSnapshot {
    /// Schema version (`CODEDB_SCHEMA_VERSION`).
    pub schema_version: u16,
    /// Active crate name.
    pub crate_name: String,
    /// Content-addressed crate source digest.
    pub crate_source_hash: Digest,
    /// Indexed module rows.
    pub modules: Vec<CodeDbModRow>,
    /// Indexed resolved item rows.
    pub items: Vec<CodeDbItemRow>,
    /// Indexed call edges (1-to-1 with `CallGraphView::all_call_edges`).
    pub call_edges: Vec<CodeDbCallRow>,
    /// Indexed type-use edges (1-to-1 with `CallGraphView::all_type_use_edges`).
    pub type_uses: Vec<CodeDbTypeUseRow>,
    /// Indexed topological SCC rows.
    pub sccs: Vec<CodeDbSccRow>,
    /// Indexed checker-attributed obligation rows.
    pub obligations: Vec<CodeDbObRow>,
}

impl Drop for CodeDbSnapshot {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CodeDbSnapshot {
            schema_version: _,
            crate_name,
            crate_source_hash: _,
            modules,
            items,
            call_edges,
            type_uses,
            sccs,
            obligations,
        } = self;
        let _ = (crate_name, modules, items, call_edges, type_uses, sccs, obligations);
    }
}

// ---- SQLite Capability Effect, CLI Query Commands & Write Statistics --------------------------------

/// Error returned when persisting or querying a SQLite code database.
pub enum SqlDbErr {
    /// Underlying OS or subprocess I/O failure.
    Os(OsError),
    /// SQLite reported a statement execution or schema error.
    SqlError(String),
    /// Database schema version did not match `CODEDB_SCHEMA_VERSION`.
    SchemaMismatch {
        /// Found schema version.
        found: u16,
        /// Expected schema version.
        expected: u16,
    },
}

impl Drop for SqlDbErr {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            SqlDbErr::SqlError(msg) => {
                let _ = msg;
            }
            SqlDbErr::Os(_) | SqlDbErr::SchemaMismatch { .. } => {}
        }
    }
}

/// Capability effect abstracting SQLite + FTS5 execution (handled by pinned `sqlite3` binary
/// or C ABI without any Python or external scripting).
pub effect SqlDb {
    /// Executes one or more SQL DDL/DML statements transactionally against the target DB.
    fn exec_sql(db_path: &str, sql: &str) -> Result<(), SqlDbErr>;

    /// Executes a read-only SQL query (including `items_fts MATCH ..`) returning tabular string rows.
    fn query_rows(db_path: &str, sql: &str) -> Result<Vec<Vec<String>>, SqlDbErr>;
}

/// Structural CLI query dispatched over `CodeDbSnapshot` / `Queries`.
pub enum CodeDbQuery {
    /// `--map [crate|mod]`: structural crate/module/item inventory.
    Map {
        /// Optional crate or module path prefix filter.
        prefix_filter: Option<String>,
    },
    /// `--sym <name>`: symbol definition, kind, visibility, SCC, and obligation summary.
    Sym {
        /// Exact or suffix symbol path to resolve.
        name: String,
    },
    /// `--callers <item>`: every incoming call edge targeting `item`.
    Callers {
        /// Target callee `ItemId`.
        callee: ItemId,
    },
    /// `--callees <item>`: every outgoing call edge originating from `item`.
    Callees {
        /// Source caller `ItemId`.
        caller: ItemId,
    },
    /// `--path <from> <to>`: shortest directed call path from `from` to `to` inclusive.
    Path {
        /// Starting caller `ItemId`.
        from: ItemId,
        /// Destination callee `ItemId`.
        to: ItemId,
    },
    /// `--type-users <ty_item>`: every item referencing nominal type `ty_item`.
    TypeUsers {
        /// Nominal type `ItemId`.
        ty_item: ItemId,
    },
    /// Full-text FTS5 query against `items_fts`.
    FtsSearch {
        /// FTS5 query string.
        query: String,
        /// Maximum result rows (`>= 1`).
        limit: usize,
    },
}

impl Drop for CodeDbQuery {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            CodeDbQuery::Map { prefix_filter } => {
                let _ = prefix_filter;
            }
            CodeDbQuery::Sym { name } => {
                let _ = name;
            }
            CodeDbQuery::FtsSearch { query, limit: _ } => {
                let _ = query;
            }
            CodeDbQuery::Callers { .. }
            | CodeDbQuery::Callees { .. }
            | CodeDbQuery::Path { .. }
            | CodeDbQuery::TypeUsers { .. } => {}
        }
    }
}

/// Summary statistics returned after writing a `CodeDbSnapshot` to SQLite (`build/code.db`).
pub struct CodeDbWriteStats {
    /// Written module row count.
    pub modules_written: usize,
    /// Written item row count (mirrored into `items_fts`).
    pub items_written: usize,
    /// Written call-edge row count (zero dropped calls).
    pub call_edges_written: usize,
    /// Written type-use row count.
    pub type_uses_written: usize,
    /// Written SCC row count.
    pub sccs_written: usize,
    /// Written obligation row count.
    pub obligations_written: usize,
}

impl Copy for CodeDbWriteStats {
    open(pub) fn copy(&self) -> (r: CodeDbWriteStats)
        ensures r == *self
    {
        CodeDbWriteStats {
            modules_written: self.modules_written,
            items_written: self.items_written,
            call_edges_written: self.call_edges_written,
            type_uses_written: self.type_uses_written,
            sccs_written: self.sccs_written,
            obligations_written: self.obligations_written,
        }
    }
}

impl Clone for CodeDbWriteStats {
    open(pub) fn clone(&self) -> (c: CodeDbWriteStats)
        ensures c == *self
    {
        self.copy()
    }
}

// ---- Ghost Completeness Invariants (Prevention) ---------------------------------------------

/// Ghost predicate: `rows` contains every single `CallEdge` present in `graph.all_call_edges()`
/// with identical `(caller, callee, kind, core_pt, is_body_dep)` (zero dropped calls).
pub open(pub) ghost fn codedb_covers_call_graph_spec(
    graph: &CallGraphView,
    rows: Seq<CodeDbCallRow>,
) -> Prop {
    rows.len() == graph.all_call_edges().view().len()
        && forall i: Nat {
            i < graph.all_call_edges().view().len() ==> (
                rows.index_at(i).caller == graph.all_call_edges().view().index_at(i).caller
                    && rows.index_at(i).callee == graph.all_call_edges().view().index_at(i).callee
                    && rows.index_at(i).kind == graph.all_call_edges().view().index_at(i).kind
                    && rows.index_at(i).core_pt == graph.all_call_edges().view().index_at(i).core_pt
                    && rows.index_at(i).is_body_dep
                        == graph.all_call_edges().view().index_at(i).is_body_dep
            )
        }
}

/// Ghost predicate: `rows` contains every `TypeUseEdge` present in `graph.all_type_use_edges()`.
pub open(pub) ghost fn codedb_covers_type_users_spec(
    graph: &CallGraphView,
    rows: Seq<CodeDbTypeUseRow>,
) -> Prop {
    rows.len() == graph.all_type_use_edges().view().len()
        && forall i: Nat {
            i < graph.all_type_use_edges().view().len() ==> (
                rows.index_at(i).user == graph.all_type_use_edges().view().index_at(i).user
                    && rows.index_at(i).used_type
                        == graph.all_type_use_edges().view().index_at(i).used_type
                    && rows.index_at(i).kind == graph.all_type_use_edges().view().index_at(i).kind
            )
        }
}

/// Ghost predicate: every resolved direct internal Core₀ call in `core` is present in `rows`
/// at the exact same `Pt` (end-to-end hole-12 property for `tools/codedb`).
pub open(pub) ghost fn codedb_covers_core_direct_calls_spec(
    core: &Core0View,
    rows: Seq<CodeDbCallRow>,
) -> Prop {
    forall fi: Nat, ci: Nat {
        (fi < core.funs().view().len()
            && ci < core.funs().view().index_at(fi).calls.view().len())
            ==> match (
                core.funs().view().index_at(fi).item_id,
                core.funs().view().index_at(fi).calls.view().index_at(ci).callee,
            ) {
                (Option::Some(caller_id), CoreCalleeKind::Direct(callee_fid)) => {
                    match core.item_for_fun(callee_fid) {
                        Option::Some(callee_id) => exists ri: Nat {
                            ri < rows.len()
                                && rows.index_at(ri).caller == caller_id
                                && rows.index_at(ri).callee == callee_id
                                && rows.index_at(ri).core_pt
                                    == Option::Some(
                                        core.funs().view().index_at(fi).calls.view().index_at(ci).pt,
                                    )
                        },
                        Option::None => true,
                    }
                }
                _ => true,
            }
    }
}

// ---- Indexing, Structural Queries & SQLite Persistence ----------------------------------------------

/// Copies every `CallEdge` directly from `graph` into `CodeDbCallRow`s without dropping a single call.
pub fn copy_call_edges_from_graph(graph: &CallGraphView) -> (rows: Vec<CodeDbCallRow>)
    with Alloc + Steps
    ensures codedb_covers_call_graph_spec(graph, rows.view())
{
    let edges = graph.all_call_edges();
    let mut out: Vec<CodeDbCallRow> = Vec::new();
    for i in 0usize..edges.len()
        invariant out.len() == i
        invariant forall k in 0usize..i {
            out[k].caller == edges[k].caller
                && out[k].callee == edges[k].callee
                && out[k].kind == edges[k].kind
                && out[k].core_pt == edges[k].core_pt
                && out[k].is_body_dep == edges[k].is_body_dep
        }
    {
        Steps::tick(1u64);
        out.push(CodeDbCallRow::from_call_edge(edges[i]));
    }
    out
}

/// Copies every `TypeUseEdge` directly from `graph` into `CodeDbTypeUseRow`s.
pub fn copy_type_uses_from_graph(graph: &CallGraphView) -> (rows: Vec<CodeDbTypeUseRow>)
    with Alloc + Steps
    ensures codedb_covers_type_users_spec(graph, rows.view())
{
    let edges = graph.all_type_use_edges();
    let mut out: Vec<CodeDbTypeUseRow> = Vec::new();
    for i in 0usize..edges.len()
        invariant out.len() == i
        invariant forall k in 0usize..i {
            out[k].user == edges[k].user
                && out[k].used_type == edges[k].used_type
                && out[k].kind == edges[k].kind
        }
    {
        Steps::tick(1u64);
        out.push(CodeDbTypeUseRow::from_type_use_edge(edges[i]));
    }
    out
}

// ---- Private Formatting, SQL Escaping & Query Helpers -----------------------------------------------

/// Formats a structured `Name` in canonical `a::b::c` syntax into `out`.
fn write_codedb_name(name: &Name, out: &mut String) with Alloc {
    let cs = name.components();
    for i in 0usize..cs.len() {
        if i > 0usize {
            out.push_str("::");
        }
        match &cs[i] {
            NameComponent::Str(seg) => out.push_str(seg.as_str()),
            NameComponent::Num(n) => {
                let _ = Display::fmt(n, out);
            }
        }
    }
}

/// Formats a structured `Name` as a freshly allocated `String`.
fn codedb_name_to_string(name: &Name) -> String with Alloc {
    let mut s = String::new();
    write_codedb_name(name, &mut s);
    s
}

/// Canonical lowercase label for `TypeUseKind` stored in the `type_uses` SQLite table.
fn type_use_kind_str(kind: TypeUseKind) -> &'static str {
    match kind {
        TypeUseKind::ParamType => "param",
        TypeUseKind::ReturnType => "return",
        TypeUseKind::StructField => "struct_field",
        TypeUseKind::EnumVariantField => "enum_variant_field",
        TypeUseKind::ImplSelfType => "impl_self",
        TypeUseKind::ImplTraitType => "impl_trait",
        TypeUseKind::GenericBound => "generic_bound",
        TypeUseKind::LocalOrExprType => "local_or_expr",
        TypeUseKind::TypeAliasRhs => "type_alias",
        TypeUseKind::ContractClause => "contract_clause",
    }
}

/// Canonical lowercase label for `CallSiteKind` printed by `--callers` / `--callees`.
fn call_site_kind_str(kind: CallSiteKind) -> &'static str {
    match kind {
        CallSiteKind::DirectExec => "direct",
        CallSiteKind::TailCallExec => "tailcall",
        CallSiteKind::IndirectFnRef => "fn_ref",
        CallSiteKind::ExternCall => "extern",
        CallSiteKind::ExtOpCall => "ext_op",
        CallSiteKind::DropGlue => "drop",
        CallSiteKind::HandlerDispatch => "handler",
        CallSiteKind::GhostCall => "ghost",
        CallSiteKind::LawHintRef => "law_hint",
        CallSiteKind::ComptimeCall => "comptime",
    }
}

/// Appends `'escaped'` SQL string literal into `out`.
fn push_sql_quoted(out: &mut String, raw: &str) with Alloc {
    let esc = sql_escape_string(raw);
    out.push('\'');
    out.push_str(esc.as_str());
    out.push('\'');
}

/// Formats an item's path from `Queries` or falls back to `item:<id>`.
fn format_item_path_or_id(q: &Queries, id: ItemId) -> String with Alloc {
    match q.item(id) {
        Option::Some(it) => codedb_name_to_string(&it.path),
        Option::None => {
            let mut s = String::from_str("item:");
            let _ = Display::fmt(&id.index(), &mut s);
            s
        }
    }
}

/// Builds a complete whole-program `CodeDbSnapshot` directly from `tools::query::tests::Queries`,
/// guaranteeing 1-to-1 coverage of `q.graph()` (zero dropped calls).
pub fn index_from_queries(q: &Queries) -> (snap: CodeDbSnapshot) with Alloc + Steps + div
    ensures snap.schema_version == CODEDB_SCHEMA_VERSION
    ensures snap.items.len() == q.all_items().len()
    ensures codedb_covers_call_graph_spec(q.graph(), snap.call_edges.view())
    ensures codedb_covers_type_users_spec(q.graph(), snap.type_uses.view())
{
    let crate_name = String::from_str(q.crate_name());
    let crate_source_hash = q.crate_source_hash();

    let all_mods = q.hir().all_modules();
    let mut modules: Vec<CodeDbModRow> = Vec::with_capacity(all_mods.len());
    for i in 0usize..all_mods.len()
        invariant modules.len() == i
    {
        Steps::tick(1u64);
        let m = &all_mods[i];
        modules.push(CodeDbModRow {
            mod_id: m.mod_id,
            crate_name: crate_name.clone(),
            parent_mod: m.parent,
            path: m.path.clone(),
            item_count: m.items.len(),
            span: m.span.copy(),
        });
    }

    let all_items = q.all_items();
    let obs_table = q.obligations();
    let graph = q.graph();
    let mut items: Vec<CodeDbItemRow> = Vec::with_capacity(all_items.len());
    for i in 0usize..all_items.len()
        invariant items.len() == i
    {
        Steps::tick(1u64);
        let it = &all_items[i];
        let (fun_id, core_inst_count) = match q.core_fun(it.id) {
            Option::Some(cf) => (Option::Some(cf.fun_id), cf.total_inst_count),
            Option::None => (Option::None, 0usize),
        };
        let ob_count = obs_table.for_item(it.id).len();
        let scc_id = graph.scc_of(it.id);
        let is_recursive = graph.is_recursive(it.id);
        items.push(CodeDbItemRow {
            item_id: it.id,
            crate_name: crate_name.clone(),
            mod_id: it.parent_mod,
            path: it.path.clone(),
            kind: it.kind,
            mode: it.mode,
            vis: it.vis,
            open_scope: it.open_scope,
            is_open_exec: it.is_open_exec_fn(),
            fun_id,
            core_inst_count,
            ob_count,
            scc_id,
            is_recursive,
            span: it.span.copy(),
        });
    }

    let call_edges = copy_call_edges_from_graph(graph);
    let type_uses = copy_type_uses_from_graph(graph);

    let graph_sccs = graph.sccs();
    let mut sccs: Vec<CodeDbSccRow> = Vec::with_capacity(graph_sccs.len());
    for i in 0usize..graph_sccs.len() {
        Steps::tick(1u64);
        let s = &graph_sccs[i];
        let mut members: Vec<ItemId> = Vec::with_capacity(s.members.len());
        for mi in 0usize..s.members.len() {
            members.push(s.members[mi]);
        }
        let mut dep_sccs: Vec<SccId> = Vec::with_capacity(s.dep_sccs.len());
        for di in 0usize..s.dep_sccs.len() {
            dep_sccs.push(s.dep_sccs[di]);
        }
        sccs.push(CodeDbSccRow {
            scc_id: s.id,
            rec_kind: s.rec_kind,
            is_ghost_scc: s.is_ghost_scc,
            members,
            dep_sccs,
        });
    }

    let all_leaves = q.leaves().all_leaves();
    let mut obligations: Vec<CodeDbObRow> = Vec::with_capacity(all_leaves.len());
    for i in 0usize..all_leaves.len() {
        Steps::tick(1u64);
        let lf = &all_leaves[i];
        obligations.push(CodeDbObRow {
            owner_item: lf.owner_item,
            label: lf.label.clone(),
            status: lf.status,
            is_conditional: lf.is_conditional,
            is_body_dep: lf.is_body_dependent(),
            span: lf.span.copy(),
        });
    }

    CodeDbSnapshot {
        schema_version: CODEDB_SCHEMA_VERSION,
        crate_name,
        crate_source_hash,
        modules,
        items,
        call_edges,
        type_uses,
        sccs,
        obligations,
    }
}

/// Escapes single quotes in `raw` for safe SQLite string-literal embedding (`'` -> `''`).
pub fn sql_escape_string(raw: &str) -> (escaped: String) with Alloc
    ensures escaped.len() >= raw.len()
{
    let bs = raw.as_bytes();
    let mut out = String::with_capacity(bs.len());
    let mut chunk_start: usize = 0usize;
    for i in 0usize..bs.len()
        invariant chunk_start <= i
        invariant out.len() >= chunk_start
    {
        if bs[i] == b'\'' {
            if chunk_start < i && raw.is_char_boundary(chunk_start) && raw.is_char_boundary(i) {
                out.push_str(raw.sub_slice(chunk_start, i));
            }
            out.push_str("''");
            chunk_start = i + 1usize;
        }
    }
    if chunk_start < bs.len() && raw.is_char_boundary(chunk_start) {
        out.push_str(raw.sub_slice(chunk_start, bs.len()));
    }
    out
}

/// Renders transactional SQL statements inserting every row of `snap` and rebuilding `items_fts`.
pub fn render_snapshot_sql(snap: &CodeDbSnapshot) -> (sql: String) with Alloc + Steps + div
    ensures !sql.is_empty()
{
    let mut out = String::from_str("BEGIN TRANSACTION;\n");
    out.push_str(CODEDB_SCHEMA_SQL);
    out.push('\n');
    out.push_str("DELETE FROM meta;\n");
    out.push_str("DELETE FROM modules;\n");
    out.push_str("DELETE FROM items;\n");
    out.push_str("DELETE FROM call_edges;\n");
    out.push_str("DELETE FROM type_uses;\n");
    out.push_str("DELETE FROM sccs;\n");
    out.push_str("DELETE FROM obligations;\n");

    // Meta rows
    out.push_str("INSERT INTO meta (key, value) VALUES ('schema_version', '");
    let _ = Display::fmt(&snap.schema_version, &mut out);
    out.push_str("');\n");
    out.push_str("INSERT INTO meta (key, value) VALUES ('crate_name', ");
    push_sql_quoted(&mut out, snap.crate_name.as_str());
    out.push_str(");\n");
    let hash_hex = snap.crate_source_hash.to_hex_string();
    out.push_str("INSERT INTO meta (key, value) VALUES ('crate_source_hash', ");
    push_sql_quoted(&mut out, hash_hex.as_str());
    out.push_str(");\n");

    // Module rows
    for i in 0usize..snap.modules.len() {
        Steps::tick(1u64);
        let m = &snap.modules[i];
        let path_str = codedb_name_to_string(&m.path);
        out.push_str(
            "INSERT INTO modules (mod_id, crate_name, parent_mod, path, item_count) VALUES (",
        );
        let _ = Display::fmt(&m.mod_id.index(), &mut out);
        out.push_str(", ");
        push_sql_quoted(&mut out, m.crate_name.as_str());
        out.push_str(", ");
        match m.parent_mod {
            Option::Some(pm) => {
                let _ = Display::fmt(&pm.index(), &mut out);
            }
            Option::None => out.push_str("NULL"),
        }
        out.push_str(", ");
        push_sql_quoted(&mut out, path_str.as_str());
        out.push_str(", ");
        let _ = Display::fmt(&m.item_count, &mut out);
        out.push_str(");\n");
    }

    // Item rows
    for i in 0usize..snap.items.len() {
        Steps::tick(1u64);
        let it = &snap.items[i];
        let path_str = codedb_name_to_string(&it.path);
        out.push_str(
            "INSERT INTO items (item_id, crate_name, mod_id, path, kind, is_ghost, is_open_exec, scc_id, is_recursive, line, col, core_insts, ob_count) VALUES (",
        );
        let _ = Display::fmt(&it.item_id.index(), &mut out);
        out.push_str(", ");
        push_sql_quoted(&mut out, it.crate_name.as_str());
        out.push_str(", ");
        let _ = Display::fmt(&it.mod_id.index(), &mut out);
        out.push_str(", ");
        push_sql_quoted(&mut out, path_str.as_str());
        out.push_str(", ");
        push_sql_quoted(&mut out, it.kind.as_str());
        out.push_str(", ");
        out.push_str(if it.mode == HirMode::Ghost { "1" } else { "0" });
        out.push_str(", ");
        out.push_str(if it.is_open_exec { "1" } else { "0" });
        out.push_str(", ");
        match it.scc_id {
            Option::Some(sid) => {
                let _ = Display::fmt(&sid.index(), &mut out);
            }
            Option::None => out.push_str("NULL"),
        }
        out.push_str(", ");
        out.push_str(if it.is_recursive { "1" } else { "0" });
        out.push_str(", ");
        let _ = Display::fmt(&it.span.line, &mut out);
        out.push_str(", ");
        let _ = Display::fmt(&it.span.col, &mut out);
        out.push_str(", ");
        let _ = Display::fmt(&it.core_inst_count, &mut out);
        out.push_str(", ");
        let _ = Display::fmt(&it.ob_count, &mut out);
        out.push_str(");\n");
    }

    // Call edge rows (zero dropped calls)
    for i in 0usize..snap.call_edges.len() {
        Steps::tick(1u64);
        let e = &snap.call_edges[i];
        out.push_str(
            "INSERT INTO call_edges (caller, callee, kind_tag, is_body_dep, core_blk, core_at, line, col) VALUES (",
        );
        let _ = Display::fmt(&e.caller.index(), &mut out);
        out.push_str(", ");
        let _ = Display::fmt(&e.callee.index(), &mut out);
        out.push_str(", ");
        let tag_u64 = e.kind.tag() as u64;
        let _ = Display::fmt(&tag_u64, &mut out);
        out.push_str(", ");
        out.push_str(if e.is_body_dep { "1" } else { "0" });
        out.push_str(", ");
        match e.core_pt {
            Option::Some(pt) => {
                let _ = Display::fmt(&pt.blk, &mut out);
                out.push_str(", ");
                let _ = Display::fmt(&pt.at, &mut out);
            }
            Option::None => out.push_str("NULL, NULL"),
        }
        out.push_str(", ");
        let _ = Display::fmt(&e.span.line, &mut out);
        out.push_str(", ");
        let _ = Display::fmt(&e.span.col, &mut out);
        out.push_str(");\n");
    }

    // Type-use rows
    for i in 0usize..snap.type_uses.len() {
        Steps::tick(1u64);
        let tu = &snap.type_uses[i];
        out.push_str(
            "INSERT INTO type_uses (user_item, used_type, kind, line, col) VALUES (",
        );
        let _ = Display::fmt(&tu.user.index(), &mut out);
        out.push_str(", ");
        let _ = Display::fmt(&tu.used_type.index(), &mut out);
        out.push_str(", ");
        push_sql_quoted(&mut out, type_use_kind_str(tu.kind));
        out.push_str(", ");
        let _ = Display::fmt(&tu.span.line, &mut out);
        out.push_str(", ");
        let _ = Display::fmt(&tu.span.col, &mut out);
        out.push_str(");\n");
    }

    // SCC rows
    for i in 0usize..snap.sccs.len() {
        Steps::tick(1u64);
        let s = &snap.sccs[i];
        let is_rec = s.rec_kind != SccRecKind::NonRecursive;
        out.push_str(
            "INSERT INTO sccs (scc_id, is_ghost, member_count, is_recursive) VALUES (",
        );
        let _ = Display::fmt(&s.scc_id.index(), &mut out);
        out.push_str(", ");
        out.push_str(if s.is_ghost_scc { "1" } else { "0" });
        out.push_str(", ");
        let _ = Display::fmt(&s.members.len(), &mut out);
        out.push_str(", ");
        out.push_str(if is_rec { "1" } else { "0" });
        out.push_str(");\n");
    }

    // Obligation rows (exact checker status, never bare `"verified"`)
    for i in 0usize..snap.obligations.len() {
        Steps::tick(1u64);
        let ob = &snap.obligations[i];
        let mut lbl_text = String::new();
        let _ = ob.label.format_label(&mut lbl_text);
        out.push_str(
            "INSERT INTO obligations (owner_item, label, status, is_conditional, is_body_dep, line, col) VALUES (",
        );
        let _ = Display::fmt(&ob.owner_item.index(), &mut out);
        out.push_str(", ");
        push_sql_quoted(&mut out, lbl_text.as_str());
        out.push_str(", ");
        push_sql_quoted(&mut out, ob.status.as_str());
        out.push_str(", ");
        out.push_str(if ob.is_conditional { "1" } else { "0" });
        out.push_str(", ");
        out.push_str(if ob.is_body_dep { "1" } else { "0" });
        out.push_str(", ");
        let _ = Display::fmt(&ob.span.line, &mut out);
        out.push_str(", ");
        let _ = Display::fmt(&ob.span.col, &mut out);
        out.push_str(");\n");
    }

    out.push_str("INSERT INTO items_fts(items_fts) VALUES('rebuild');\n");
    out.push_str("COMMIT;\n");
    out
}

/// Persists `snap` transactionally into SQLite + FTS5 database at `db_path` (`build/code.db`).
pub fn write_snapshot_to_sqlite(
    db_path: &str,
    snap: &CodeDbSnapshot,
) -> (res: Result<CodeDbWriteStats, SqlDbErr>) with SqlDb + Steps + Alloc + div
    ensures match res {
        Result::Ok(st) => st.items_written == snap.items.len()
            && st.call_edges_written == snap.call_edges.len()
            && st.type_uses_written == snap.type_uses.len(),
        Result::Err(_) => true,
    }
{
    let sql = render_snapshot_sql(snap);
    SqlDb::exec_sql(db_path, sql.as_str())?;
    Result::Ok(CodeDbWriteStats {
        modules_written: snap.modules.len(),
        items_written: snap.items.len(),
        call_edges_written: snap.call_edges.len(),
        type_uses_written: snap.type_uses.len(),
        sccs_written: snap.sccs.len(),
        obligations_written: snap.obligations.len(),
    })
}

/// Queries incoming callers for `callee` directly via `q.callers(callee)` (`--callers`).
pub fn query_callers(q: &Queries, callee: ItemId) -> (edges: Vec<CallEdge>) with Alloc
    ensures edges.len() <= q.graph().call_edge_count()
{
    q.callers(callee)
}

/// Queries outgoing callees for `caller` directly via `q.callees(caller)` (`--callees`).
pub fn query_callees(q: &Queries, caller: ItemId) -> (edges: Vec<CallEdge>) with Alloc
    ensures edges.len() <= q.graph().call_edge_count()
{
    q.callees(caller)
}

/// Queries the shortest directed call path from `from` to `to` directly via `q.graph()` (`--path`).
pub fn query_shortest_path(
    q: &Queries,
    from: ItemId,
    to: ItemId,
) -> (path: Option<Vec<ItemId>>) with Alloc + Steps
    ensures match &path {
        Option::Some(p) => p.len() >= 1usize
            && p.view().index_at(0) == from
            && p.view().index_at(p.view().len() - 1) == to,
        Option::None => true,
    }
{
    q.graph().shortest_call_path(from, to)
}

/// Queries every item referencing nominal type `ty_item` directly via `q.type_users` (`--type-users`).
pub fn query_type_users(q: &Queries, ty_item: ItemId) -> (edges: Vec<TypeUseEdge>) with Alloc
    ensures edges.len() <= q.graph().type_use_edge_count()
{
    q.type_users(ty_item)
}

/// Executes a structural CLI `CodeDbQuery` (`--map`, `--sym`, `--callers`, `--callees`, `--path`,
/// `--type-users`, or FTS5 search) and formats deterministic ASCII output.
pub fn run_codedb_query(
    q: &Queries,
    db_path: Option<&str>,
    query: &CodeDbQuery,
) -> (res: Result<String, SqlDbErr>) with SqlDb + Steps + Alloc + div
    ensures true
{
    match query {
        CodeDbQuery::Map { prefix_filter } => {
            let mut out = String::from_str("crate ");
            out.push_str(q.crate_name());
            out.push('\n');
            let mods = q.hir().all_modules();
            for mi in 0usize..mods.len() {
                Steps::tick(1u64);
                let m = &mods[mi];
                let mpath = codedb_name_to_string(&m.path);
                let matches_prefix = match prefix_filter {
                    Option::Some(pref) => {
                        mpath.as_str().starts_with(pref.as_str())
                            || q.crate_name().starts_with(pref.as_str())
                    }
                    Option::None => true,
                };
                if !matches_prefix {
                    continue;
                }
                out.push_str("  mod ");
                out.push_str(mpath.as_str());
                out.push_str(" (");
                let _ = Display::fmt(&m.items.len(), &mut out);
                out.push_str(" items)\n");
                for ii in 0usize..m.items.len() {
                    if let Option::Some(it) = q.item(m.items[ii]) {
                        let ipath = codedb_name_to_string(&it.path);
                        out.push_str("    ");
                        out.push_str(it.kind.as_str());
                        out.push(' ');
                        out.push_str(ipath.as_str());
                        if it.is_open_exec_fn() {
                            out.push_str(" [open]");
                        }
                        if q.graph().is_recursive(it.id) {
                            out.push_str(" [rec]");
                        }
                        out.push_str(" :");
                        let _ = Display::fmt(&it.span.line, &mut out);
                        out.push(':');
                        let _ = Display::fmt(&it.span.col, &mut out);
                        out.push('\n');
                    }
                }
            }
            Result::Ok(out)
        }
        CodeDbQuery::Sym { name } => {
            let mut out = String::new();
            let all_items = q.all_items();
            let mut found: usize = 0usize;
            for i in 0usize..all_items.len() {
                Steps::tick(1u64);
                let it = &all_items[i];
                let ipath = codedb_name_to_string(&it.path);
                let leaf_match = {
                    let cs = it.path.components();
                    if cs.len() > 0usize {
                        match &cs[cs.len() - 1usize] {
                            NameComponent::Str(s) => s.as_str() == name.as_str(),
                            NameComponent::Num(_) => false,
                        }
                    } else {
                        false
                    }
                };
                if ipath.as_str() == name.as_str() || leaf_match || ipath.as_str().ends_with(name.as_str()) {
                    found += 1usize;
                    out.push_str(it.kind.as_str());
                    out.push(' ');
                    out.push_str(ipath.as_str());
                    out.push_str(" (item:");
                    let _ = Display::fmt(&it.id.index(), &mut out);
                    out.push_str(", vis:");
                    out.push_str(match it.vis {
                        Visibility::Pub => "pub",
                        Visibility::Crate => "pub(crate)",
                        Visibility::Private => "priv",
                    });
                    out.push_str(", open:");
                    out.push_str(match it.open_scope {
                        OpenScope::Closed => "closed",
                        OpenScope::Module => "mod",
                        OpenScope::Crate => "crate",
                        OpenScope::Pub => "pub",
                    });
                    out.push_str(", line:");
                    let _ = Display::fmt(&it.span.line, &mut out);
                    out.push(':');
                    let _ = Display::fmt(&it.span.col, &mut out);
                    out.push_str(", callers:");
                    let _ = Display::fmt(&query_callers(q, it.id).len(), &mut out);
                    out.push_str(", callees:");
                    let _ = Display::fmt(&query_callees(q, it.id).len(), &mut out);
                    out.push_str(", obs:");
                    let _ = Display::fmt(&q.obligations().for_item(it.id).len(), &mut out);
                    out.push_str(")\n");
                }
            }
            if found == 0usize {
                out.push_str("no symbol matching `");
                out.push_str(name.as_str());
                out.push_str("`\n");
            }
            Result::Ok(out)
        }
        CodeDbQuery::Callers { callee } => {
            let edges = query_callers(q, *callee);
            let mut out = String::new();
            for i in 0usize..edges.len() {
                Steps::tick(1u64);
                let e = &edges[i];
                let caller_str = format_item_path_or_id(q, e.caller);
                out.push_str(caller_str.as_str());
                out.push_str(" [");
                out.push_str(call_site_kind_str(e.kind));
                if e.is_body_dep {
                    out.push_str(", body_dep");
                }
                out.push_str("] :");
                let _ = Display::fmt(&e.span.line, &mut out);
                out.push(':');
                let _ = Display::fmt(&e.span.col, &mut out);
                out.push('\n');
            }
            Result::Ok(out)
        }
        CodeDbQuery::Callees { caller } => {
            let edges = query_callees(q, *caller);
            let mut out = String::new();
            for i in 0usize..edges.len() {
                Steps::tick(1u64);
                let e = &edges[i];
                let callee_str = format_item_path_or_id(q, e.callee);
                out.push_str(callee_str.as_str());
                out.push_str(" [");
                out.push_str(call_site_kind_str(e.kind));
                if e.is_body_dep {
                    out.push_str(", body_dep");
                }
                out.push_str("] :");
                let _ = Display::fmt(&e.span.line, &mut out);
                out.push(':');
                let _ = Display::fmt(&e.span.col, &mut out);
                out.push('\n');
            }
            Result::Ok(out)
        }
        CodeDbQuery::Path { from, to } => {
            let mut out = String::new();
            match query_shortest_path(q, *from, *to) {
                Option::Some(path) => {
                    for i in 0usize..path.len() {
                        if i > 0usize {
                            out.push_str(" -> ");
                        }
                        let seg = format_item_path_or_id(q, path[i]);
                        out.push_str(seg.as_str());
                    }
                    out.push('\n');
                }
                Option::None => {
                    out.push_str("no directed call path found\n");
                }
            }
            Result::Ok(out)
        }
        CodeDbQuery::TypeUsers { ty_item } => {
            let edges = query_type_users(q, *ty_item);
            let mut out = String::new();
            for i in 0usize..edges.len() {
                Steps::tick(1u64);
                let e = &edges[i];
                let user_str = format_item_path_or_id(q, e.user);
                out.push_str(user_str.as_str());
                out.push_str(" [");
                out.push_str(type_use_kind_str(e.kind));
                out.push_str("] :");
                let _ = Display::fmt(&e.span.line, &mut out);
                out.push(':');
                let _ = Display::fmt(&e.span.col, &mut out);
                out.push('\n');
            }
            Result::Ok(out)
        }
        CodeDbQuery::FtsSearch { query: fts_q, limit } => {
            let eff_limit = if *limit == 0usize { 1usize } else { *limit };
            match db_path {
                Option::Some(path) => {
                    let mut sql = String::from_str(
                        "SELECT rowid, path, crate_name, kind FROM items_fts WHERE items_fts MATCH ",
                    );
                    push_sql_quoted(&mut sql, fts_q.as_str());
                    sql.push_str(" LIMIT ");
                    let _ = Display::fmt(&eff_limit, &mut sql);
                    sql.push(';');
                    let rows = SqlDb::query_rows(path, sql.as_str())?;
                    let mut out = String::new();
                    for ri in 0usize..rows.len() {
                        let row = &rows[ri];
                        for ci in 0usize..row.len() {
                            if ci > 0usize {
                                out.push('\t');
                            }
                            out.push_str(row[ci].as_str());
                        }
                        out.push('\n');
                    }
                    Result::Ok(out)
                }
                Option::None => {
                    let mut out = String::new();
                    let all_items = q.all_items();
                    let mut emitted: usize = 0usize;
                    for i in 0usize..all_items.len() {
                        Steps::tick(1u64);
                        if emitted >= eff_limit {
                            break;
                        }
                        let it = &all_items[i];
                        let ipath = codedb_name_to_string(&it.path);
                        if ipath.as_str().contains_str(fts_q.as_str())
                            || it.kind.as_str().contains_str(fts_q.as_str())
                        {
                            let _ = Display::fmt(&it.id.index(), &mut out);
                            out.push('\t');
                            out.push_str(ipath.as_str());
                            out.push('\t');
                            out.push_str(q.crate_name());
                            out.push('\t');
                            out.push_str(it.kind.as_str());
                            out.push('\n');
                            emitted += 1usize;
                        }
                    }
                    Result::Ok(out)
                }
            }
        }
    }
}

// ---- Hole-12 Completeness Laws ----------------------------------------------------------------------

/// End-to-end hole-12 theorem: because `CodeDbCallRow`s cover `CallGraphView::all_call_edges()`
/// 1-to-1 and `CallGraphView` covers every direct Core₀ call, the indexed code database never
/// drops any resolved direct internal call present in `Core0View`.
pub law codedb_call_rows_cover_all_core_direct_calls(
    core: &Core0View,
    graph: &CallGraphView,
    rows: Seq<CodeDbCallRow>,
)
    requires call_graph_covers_core_direct_calls_spec(core, graph.all_call_edges().view())
    requires codedb_covers_call_graph_spec(graph, rows)
    ensures codedb_covers_core_direct_calls_spec(core, rows)
    by crush([
        call_graph_covers_core_direct_calls_spec,
        codedb_covers_call_graph_spec,
        codedb_covers_core_direct_calls_spec,
    ]);

/// Projecting a `CallEdge` to a `CodeDbCallRow` preserves `caller`, `callee`, `kind`, and `core_pt`.
#[simp]
pub law codedb_call_row_from_edge_lossless(edge: CallEdge)
    ensures CodeDbCallRow::from_call_edge(edge).caller == edge.caller
        && CodeDbCallRow::from_call_edge(edge).callee == edge.callee
        && CodeDbCallRow::from_call_edge(edge).kind == edge.kind
        && CodeDbCallRow::from_call_edge(edge).core_pt == edge.core_pt
    by crush([CodeDbCallRow::from_call_edge]);
