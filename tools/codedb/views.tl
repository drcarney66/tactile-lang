//! Zero-server static architecture and Dependency Structure Matrix (DSM) HTML viewer generator
//! (`tools/codedb/views.tl`).
//!
//! L9 userland architecture visualizer (`build/views/index.html`):
//! - Builds crate-level, module-level, and SCC-level Dependency Structure Matrices (DSMs) directly
//!   from `crate::index::CodeDbSnapshot` and `tools::query::tests::Queries` (zero dropped calls).
//! - Highlights L0–L9 upward layer violations using `tools::policy::ratchets::workspace_crate_layer`
//!   while permitting `[proof] tactics` proof-only edges (`is_proof_only == true`).
//! - Renders a completely self-contained, zero-server static HTML bundle (`build/views/index.html`)
//!   with embedded DSM JSON, interactive cycle/SCC inspection, and exact checker-attributed
//!   obligation overlays (never bare `"verified"`), written atomically via `std::os::fs::write_atomic`.

use crate::index::CodeDbSnapshot;
use compiler::model::shape::SccRecKind;
use compiler::query::graph::SccId;
use compiler::query::hir::{ItemId, QueryModId};
use door::types::Digest;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use lang::world::World;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::Steps;
use std::fmt::Display;
use std::os::fs::{create_dir_all, write_atomic};
use std::os::io::OsError;
use std::tools::blake3::hash as blake3_hash;
use std::tools::json::{JsonValue, to_string as json_to_string};
use tactics_api::attrs::simp;
use term::names::{Name, NameComponent};
use tools::policy::ratchets::workspace_crate_layer;
use tools::query::tests::Queries;

// ---- DSM Granularity & Layer-Violation Classification -----------------------------------------------

/// Default static viewer output filename inside `out_dir`.
pub const STATIC_VIEW_INDEX_FILENAME: &'static str = "index.html";

/// Granularity of rows and columns in a generated Dependency Structure Matrix (`DsmMatrix`).
pub enum DsmGranularity {
    /// One row/column per workspace crate ordered by L0–L9 architectural layer.
    CrateLevel,
    /// One row/column per resolved module in the crate's `mod` tree.
    ModuleLevel,
    /// One row/column per bottom-up topological SCC (`0` = leaf SCCs).
    SccLevel,
}

impl DsmGranularity {
    /// Canonical single-byte discriminant (`0..=2`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t <= 2u8
    {
        match self {
            DsmGranularity::CrateLevel => 0u8,
            DsmGranularity::ModuleLevel => 1u8,
            DsmGranularity::SccLevel => 2u8,
        }
    }

    /// Canonical lowercase label serialized into the static HTML JSON bundle.
    pub open(pub) fn as_str(self) -> (s: &'static str)
        ensures !s.is_empty()
    {
        match self {
            DsmGranularity::CrateLevel => "crate",
            DsmGranularity::ModuleLevel => "module",
            DsmGranularity::SccLevel => "scc",
        }
    }
}

impl Copy for DsmGranularity {
    open(pub) fn copy(&self) -> (r: DsmGranularity)
        ensures r == *self
    {
        match self {
            DsmGranularity::CrateLevel => DsmGranularity::CrateLevel,
            DsmGranularity::ModuleLevel => DsmGranularity::ModuleLevel,
            DsmGranularity::SccLevel => DsmGranularity::SccLevel,
        }
    }
}

impl Clone for DsmGranularity {
    open(pub) fn clone(&self) -> (c: DsmGranularity)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for DsmGranularity {
    open(pub) fn eq(&self, other: &DsmGranularity) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().tag() == other.copy().tag()
    }
    law eq_spec(a, b) by crush([DsmGranularity::eq, DsmGranularity::tag]);
}

/// Architectural layer violation predicate matching `tools/policy/ratchets.tl`:
/// returns `true` iff both endpoints belong to L0–L9, `from_layer < to_layer` (upward dependency),
/// and the edge is NOT a proof-check-only `[proof] tactics` edge.
pub open(pub) fn is_upward_layer_violation(
    from_layer: Option<u8>,
    to_layer: Option<u8>,
    is_proof_only: bool,
) -> (bad: bool)
    ensures is_proof_only ==> !bad
    ensures match (from_layer, to_layer) {
        (Option::Some(fl), Option::Some(tl)) => bad <==> (!is_proof_only && fl < tl),
        _ => !bad,
    }
{
    if is_proof_only {
        false
    } else {
        match (from_layer, to_layer) {
            (Option::Some(fl), Option::Some(tl)) => fl < tl,
            _ => false,
        }
    }
}

// ---- DSM Matrix & Static HTML Viewer Records --------------------------------------------------------

/// One row/column entity in a Dependency Structure Matrix (`DsmMatrix`).
pub struct DsmNode {
    /// Dense matrix index (`0 <= idx < matrix.nodes.len()`).
    pub idx: usize,
    /// Human-readable crate, module, or SCC label.
    pub name: String,
    /// Architectural layer `L0..L9` when known (`workspace_crate_layer`).
    pub layer: Option<u8>,
    /// Number of resolved items grouped in this node.
    pub item_count: usize,
    /// Number of `open` exec functions inside this node (highlights proof-surface hot spots).
    pub open_exec_count: usize,
    /// Total obligations owned by items inside this node.
    pub ob_count: usize,
    /// True iff this node represents a recursive SCC (`SelfRecursive` or `MutualRecursive`).
    pub is_recursive_scc: bool,
}

impl Drop for DsmNode {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let DsmNode {
            idx: _,
            name,
            layer: _,
            item_count: _,
            open_exec_count: _,
            ob_count: _,
            is_recursive_scc: _,
        } = self;
        let _ = name;
    }
}

/// One non-empty off-diagonal or diagonal directed cell `(from_idx -> to_idx)` in `DsmMatrix`.
pub struct DsmCell {
    /// Dependent (caller/importer) node index.
    pub from_idx: usize,
    /// Dependency (callee/imported) node index.
    pub to_idx: usize,
    /// Total directed edges aggregated in this cell (`exec_edge_count + ghost_edge_count + type_use_count`).
    pub total_edges: usize,
    /// Count of runtime executable call edges (`CallSiteKind::is_exec`).
    pub exec_edges: usize,
    /// Count of ghost/proof call and hint edges (`CallSiteKind::is_ghost`).
    pub ghost_edges: usize,
    /// Count of nominal type-user edges (`TypeUseEdge`).
    pub type_use_edges: usize,
    /// True iff this cell crosses L0–L9 upward (`is_upward_layer_violation`).
    pub is_upward_violation: bool,
    /// True iff every edge in this cell is a proof-check-only `[proof] tactics` edge.
    pub is_proof_only: bool,
}

impl Copy for DsmCell {
    open(pub) fn copy(&self) -> (r: DsmCell)
        ensures r == *self
    {
        DsmCell {
            from_idx: self.from_idx,
            to_idx: self.to_idx,
            total_edges: self.total_edges,
            exec_edges: self.exec_edges,
            ghost_edges: self.ghost_edges,
            type_use_edges: self.type_use_edges,
            is_upward_violation: self.is_upward_violation,
            is_proof_only: self.is_proof_only,
        }
    }
}

impl Clone for DsmCell {
    open(pub) fn clone(&self) -> (c: DsmCell)
        ensures c == *self
    {
        self.copy()
    }
}

/// Complete Dependency Structure Matrix computed from `CodeDbSnapshot` and `Queries`.
pub struct DsmMatrix {
    /// Granularity of this DSM (`CrateLevel`, `ModuleLevel`, `SccLevel`).
    pub granularity: DsmGranularity,
    /// Ordered matrix nodes (`nodes[i].idx == i`).
    pub nodes: Vec<DsmNode>,
    /// Non-empty sparse DSM cells in deterministic `(from_idx, to_idx)` order.
    pub cells: Vec<DsmCell>,
    /// Count of cells flagged with `is_upward_violation == true`.
    pub upward_violation_count: usize,
    /// Count of nodes representing recursive SCCs.
    pub recursive_scc_count: usize,
}

impl Drop for DsmMatrix {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let DsmMatrix {
            granularity: _,
            nodes,
            cells,
            upward_violation_count: _,
            recursive_scc_count: _,
        } = self;
        let _ = (nodes, cells);
    }
}

/// Configuration for emitting zero-server static architecture/DSM HTML views (`build/views/`).
pub struct ViewEmitConfig {
    /// Output directory path (e.g. `"build/views"`).
    pub out_dir: String,
    /// Document `<title>` shown in the static viewer header.
    pub title: String,
    /// Primary DSM granularity rendered on initial open.
    pub granularity: DsmGranularity,
    /// Embed client-side symbol search index (from `CodeDbSnapshot.items`) for zero-server filtering.
    pub include_symbol_index: bool,
    /// Embed exact checker-attributed obligation overlay (never bare `"verified"`).
    pub include_obligations_overlay: bool,
}

impl Drop for ViewEmitConfig {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ViewEmitConfig {
            out_dir,
            title,
            granularity: _,
            include_symbol_index: _,
            include_obligations_overlay: _,
        } = self;
        let _ = (out_dir, title);
    }
}

/// Summary report returned after atomically writing the static HTML viewer bundle.
pub struct ViewEmitReport {
    /// Written path to the standalone `index.html` file.
    pub index_html_path: String,
    /// Byte length of the emitted standalone HTML file.
    pub total_bytes: u64,
    /// Number of DSM nodes rendered.
    pub node_count: usize,
    /// Number of sparse DSM cells rendered.
    pub cell_count: usize,
    /// Number of upward L0–L9 layer violations highlighted in the DSM.
    pub upward_violations: usize,
    /// Deterministic BLAKE3 digest of the emitted HTML bytes.
    pub content_digest: Digest,
}

impl Drop for ViewEmitReport {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ViewEmitReport {
            index_html_path,
            total_bytes: _,
            node_count: _,
            cell_count: _,
            upward_violations: _,
            content_digest: _,
        } = self;
        let _ = index_html_path;
    }
}

// ---- Ghost Specifications ---------------------------------------------------------------------------

/// Ghost predicate: every node has `nodes[i].idx == i` and every sparse cell's endpoints lie
/// strictly within `0..nodes.len()`.
pub open(pub) ghost fn dsm_matrix_well_formed_spec(dsm: &DsmMatrix) -> Prop {
    (forall i: Nat {
        i < dsm.nodes.view().len() ==> (dsm.nodes.view().index_at(i).idx as Nat) == i
    }) && (forall c: Nat {
        c < dsm.cells.view().len() ==> (
            (dsm.cells.view().index_at(c).from_idx as Nat) < dsm.nodes.view().len()
                && (dsm.cells.view().index_at(c).to_idx as Nat) < dsm.nodes.view().len()
                && dsm.cells.view().index_at(c).total_edges > 0usize
        )
    })
}

/// Ghost recursive count of sparse cells flagged as upward layer violations.
pub open(pub) ghost fn dsm_upward_violation_count_spec(cells: Seq<DsmCell>) -> Nat
    decreases cells.len()
{
    if cells.len() == 0 {
        0
    } else {
        let rest = dsm_upward_violation_count_spec(cells.subrange(1, cells.len()));
        if cells.index_at(0).is_upward_violation { rest + 1 } else { rest }
    }
}

// ---- DSM Construction & Zero-Server Static HTML Generation ------------------------------------------

// ---- Private DSM Accumulation, Escaping & Rendering Helpers -----------------------------------------

/// Formats a structured `Name` in canonical `a::b::c` syntax.
fn views_name_to_string(name: &Name) -> String with Alloc {
    let mut out = String::new();
    let cs = name.components();
    for i in 0usize..cs.len() {
        if i > 0usize {
            out.push_str("::");
        }
        match &cs[i] {
            NameComponent::Str(seg) => out.push_str(seg.as_str()),
            NameComponent::Num(n) => {
                let _ = Display::fmt(n, &mut out);
            }
        }
    }
    out
}

/// Escapes `</` inside embedded JSON script blocks as `<\/` to prevent premature `</script>` closing.
fn escape_json_for_script_tag(json_text: &str) -> String with Alloc {
    let bs = json_text.as_bytes();
    let mut out = String::with_capacity(bs.len());
    let mut chunk_start: usize = 0usize;
    let mut i: usize = 0usize;
    while i < bs.len()
        invariant chunk_start <= i && i <= bs.len()
        decreases bs.len() - i
    {
        if i + 1usize < bs.len() && bs[i] == b'<' && bs[i + 1usize] == b'/' {
            if chunk_start < i && json_text.is_char_boundary(chunk_start) && json_text.is_char_boundary(i) {
                out.push_str(json_text.sub_slice(chunk_start, i));
            }
            out.push_str("<\\/");
            i += 2usize;
            chunk_start = i;
        } else {
            i += 1usize;
        }
    }
    if chunk_start < bs.len() && json_text.is_char_boundary(chunk_start) {
        out.push_str(json_text.sub_slice(chunk_start, bs.len()));
    }
    out
}

/// Accumulates one directed edge into sparse cell list `cells`, preserving `(from_idx, to_idx) < node_count`.
fn record_dsm_edge(
    cells: &mut Vec<DsmCell>,
    nodes: &[DsmNode],
    from_idx: usize,
    to_idx: usize,
    is_exec: bool,
    is_ghost: bool,
    is_type_use: bool,
    is_proof_only: bool,
) with Alloc
    requires from_idx < nodes.len() && to_idx < nodes.len()
{
    let fl = nodes[from_idx].layer;
    let tl = nodes[to_idx].layer;
    for i in 0usize..cells.len() {
        if cells[i].from_idx == from_idx && cells[i].to_idx == to_idx {
            cells.update(i, |c| {
                c.total_edges = c.total_edges.saturating_add(1usize);
                if is_exec {
                    c.exec_edges = c.exec_edges.saturating_add(1usize);
                }
                if is_ghost {
                    c.ghost_edges = c.ghost_edges.saturating_add(1usize);
                }
                if is_type_use {
                    c.type_use_edges = c.type_use_edges.saturating_add(1usize);
                }
                c.is_proof_only = c.is_proof_only && is_proof_only;
                c.is_upward_violation = is_upward_layer_violation(fl, tl, c.is_proof_only);
            });
            return;
        }
    }
    cells.push(DsmCell {
        from_idx,
        to_idx,
        total_edges: 1usize,
        exec_edges: if is_exec { 1usize } else { 0usize },
        ghost_edges: if is_ghost { 1usize } else { 0usize },
        type_use_edges: if is_type_use { 1usize } else { 0usize },
        is_upward_violation: is_upward_layer_violation(fl, tl, is_proof_only),
        is_proof_only,
    });
}

/// Counts cells with `is_upward_violation == true`, proving equality with `dsm_upward_violation_count_spec`.
fn count_upward_violations_exact(cells: &[DsmCell]) -> (count: usize)
    ensures (count as Nat) == dsm_upward_violation_count_spec(cells.view())
{
    let mut count: usize = 0usize;
    let mut i: usize = cells.len();
    while i > 0usize
        invariant i <= cells.len()
        invariant count <= cells.len() - i
        invariant (count as Nat)
            == dsm_upward_violation_count_spec(cells.view().subrange(i as Nat, cells.view().len()))
        decreases i
    {
        i -= 1usize;
        if cells[i].is_upward_violation {
            count += 1usize;
        }
    }
    count
}

/// Escapes HTML metacharacters (`&`, `<`, `>`, `"`, `'`) for safe embedding in static HTML.
pub fn html_escape(raw: &str) -> (escaped: String) with Alloc
    ensures escaped.len() >= raw.len()
{
    let bs = raw.as_bytes();
    let mut out = String::with_capacity(bs.len());
    let mut chunk_start: usize = 0usize;
    for i in 0usize..bs.len()
        invariant chunk_start <= i
        invariant out.len() >= chunk_start
    {
        let b = bs[i];
        let repl: Option<&'static str> = if b == b'&' {
            Option::Some("&amp;")
        } else if b == b'<' {
            Option::Some("&lt;")
        } else if b == b'>' {
            Option::Some("&gt;")
        } else if b == b'"' {
            Option::Some("&quot;")
        } else if b == b'\'' {
            Option::Some("&#39;")
        } else {
            Option::None
        };
        if let Option::Some(esc) = repl {
            if chunk_start < i && raw.is_char_boundary(chunk_start) && raw.is_char_boundary(i) {
                out.push_str(raw.sub_slice(chunk_start, i));
            }
            out.push_str(esc);
            chunk_start = i + 1usize;
        }
    }
    if chunk_start < bs.len() && raw.is_char_boundary(chunk_start) {
        out.push_str(raw.sub_slice(chunk_start, bs.len()));
    }
    out
}

/// Builds a well-formed `DsmMatrix` at `granularity` directly from `snap` and `q`, computing
/// L0–L9 upward-layer flags via `workspace_crate_layer` and `is_upward_layer_violation`.
pub fn build_dsm_matrix(
    snap: &CodeDbSnapshot,
    q: &Queries,
    granularity: DsmGranularity,
) -> (dsm: DsmMatrix) with Steps + Alloc + div
    ensures dsm.granularity == granularity
    ensures dsm_matrix_well_formed_spec(&dsm)
    ensures (dsm.upward_violation_count as Nat) == dsm_upward_violation_count_spec(dsm.cells.view())
{
    let mut nodes: Vec<DsmNode> = Vec::new();
    let mut cells: Vec<DsmCell> = Vec::new();
    let mut recursive_scc_count: usize = 0usize;

    match granularity {
        DsmGranularity::CrateLevel => {
            let mut crate_names: Vec<String> = Vec::new();
            let mut seen: HashMap<String, bool> = HashMap::new();
            seen.insert(snap.crate_name.clone(), true);
            crate_names.push(snap.crate_name.clone());

            let deps = q.workspace_deps();
            for i in 0usize..deps.len() {
                Steps::tick(1u64);
                let fc = &deps[i].from_crate;
                if !seen.contains_key(fc) {
                    seen.insert(fc.clone(), true);
                    crate_names.push(fc.clone());
                }
                let tc = &deps[i].to_crate;
                if !seen.contains_key(tc) {
                    seen.insert(tc.clone(), true);
                    crate_names.push(tc.clone());
                }
            }

            // Sort crate names by ascending L0..L9 architectural layer, then lexicographically.
            if crate_names.len() > 1usize {
                for i in 1usize..crate_names.len() {
                    let mut j = i;
                    while j > 0usize
                        invariant j <= i && i < crate_names.len()
                        decreases j
                    {
                        let la = match workspace_crate_layer(crate_names[j - 1usize].as_str()) {
                            Option::Some(l) => l,
                            Option::None => 255u8,
                        };
                        let lb = match workspace_crate_layer(crate_names[j].as_str()) {
                            Option::Some(l) => l,
                            Option::None => 255u8,
                        };
                        let should_swap = lb < la
                            || (lb == la && crate_names[j].as_str() < crate_names[j - 1usize].as_str());
                        if should_swap {
                            crate_names.swap(j - 1usize, j);
                            j -= 1usize;
                        } else {
                            break;
                        }
                    }
                }
            }

            let mut crate_to_idx: HashMap<String, usize> = HashMap::with_capacity(crate_names.len());
            for i in 0usize..crate_names.len()
                invariant nodes.len() == i
                invariant forall k in 0usize..i { nodes[k].idx == k }
            {
                let cname = crate_names[i].clone();
                let layer = workspace_crate_layer(cname.as_str());
                crate_to_idx.insert(cname.clone(), i);
                nodes.push(DsmNode {
                    idx: i,
                    name: cname,
                    layer,
                    item_count: 0usize,
                    open_exec_count: 0usize,
                    ob_count: 0usize,
                    is_recursive_scc: false,
                });
            }

            // Aggregate item/open/ob stats into the active crate node.
            if let Option::Some(active_idx_ref) = crate_to_idx.get(&snap.crate_name) {
                let active_idx = *active_idx_ref;
                if active_idx < nodes.len() {
                    let mut open_cnt: usize = 0usize;
                    let mut ob_cnt: usize = 0usize;
                    for i in 0usize..snap.items.len() {
                        if snap.items[i].is_open_exec {
                            open_cnt = open_cnt.saturating_add(1usize);
                        }
                        ob_cnt = ob_cnt.saturating_add(snap.items[i].ob_count);
                    }
                    let total_items = snap.items.len();
                    nodes.update(active_idx, |n| {
                        n.item_count = total_items;
                        n.open_exec_count = open_cnt;
                        n.ob_count = ob_cnt;
                    });
                }
            }

            for i in 0usize..deps.len() {
                Steps::tick(1u64);
                let d = &deps[i];
                if let (Option::Some(fi_ref), Option::Some(ti_ref)) =
                    (crate_to_idx.get(&d.from_crate), crate_to_idx.get(&d.to_crate))
                {
                    let fi = *fi_ref;
                    let ti = *ti_ref;
                    if fi < nodes.len() && ti < nodes.len() {
                        record_dsm_edge(
                            &mut cells,
                            nodes.as_slice(),
                            fi,
                            ti,
                            !d.is_proof_only,
                            d.is_proof_only,
                            false,
                            d.is_proof_only,
                        );
                    }
                }
            }
        }
        DsmGranularity::ModuleLevel => {
            let mut mod_to_idx: HashMap<QueryModId, usize> =
                HashMap::with_capacity(snap.modules.len());
            for i in 0usize..snap.modules.len()
                invariant nodes.len() == i
                invariant forall k in 0usize..i { nodes[k].idx == k }
            {
                Steps::tick(1u64);
                let m = &snap.modules[i];
                mod_to_idx.insert(m.mod_id, i);
                nodes.push(DsmNode {
                    idx: i,
                    name: views_name_to_string(&m.path),
                    layer: workspace_crate_layer(m.crate_name.as_str()),
                    item_count: 0usize,
                    open_exec_count: 0usize,
                    ob_count: 0usize,
                    is_recursive_scc: false,
                });
            }

            let mut item_to_node: HashMap<ItemId, usize> = HashMap::with_capacity(snap.items.len());
            for i in 0usize..snap.items.len() {
                Steps::tick(1u64);
                let it = &snap.items[i];
                if let Option::Some(midx_ref) = mod_to_idx.get(&it.mod_id) {
                    let midx = *midx_ref;
                    if midx < nodes.len() {
                        item_to_node.insert(it.item_id, midx);
                        let is_open = it.is_open_exec;
                        let obs = it.ob_count;
                        nodes.update(midx, |n| {
                            n.item_count = n.item_count.saturating_add(1usize);
                            if is_open {
                                n.open_exec_count = n.open_exec_count.saturating_add(1usize);
                            }
                            n.ob_count = n.ob_count.saturating_add(obs);
                        });
                    }
                }
            }

            for i in 0usize..snap.call_edges.len() {
                Steps::tick(1u64);
                let e = &snap.call_edges[i];
                if let (Option::Some(fi_ref), Option::Some(ti_ref)) =
                    (item_to_node.get(&e.caller), item_to_node.get(&e.callee))
                {
                    let fi = *fi_ref;
                    let ti = *ti_ref;
                    if fi < nodes.len() && ti < nodes.len() {
                        let is_exec = e.kind.is_exec();
                        let is_ghost = e.kind.is_ghost();
                        record_dsm_edge(
                            &mut cells,
                            nodes.as_slice(),
                            fi,
                            ti,
                            is_exec,
                            is_ghost,
                            false,
                            is_ghost && !is_exec,
                        );
                    }
                }
            }

            for i in 0usize..snap.type_uses.len() {
                Steps::tick(1u64);
                let tu = &snap.type_uses[i];
                if let (Option::Some(fi_ref), Option::Some(ti_ref)) =
                    (item_to_node.get(&tu.user), item_to_node.get(&tu.used_type))
                {
                    let fi = *fi_ref;
                    let ti = *ti_ref;
                    if fi < nodes.len() && ti < nodes.len() {
                        record_dsm_edge(&mut cells, nodes.as_slice(), fi, ti, false, false, true, false);
                    }
                }
            }
        }
        DsmGranularity::SccLevel => {
            let crate_layer = workspace_crate_layer(snap.crate_name.as_str());
            let mut scc_to_idx: HashMap<SccId, usize> = HashMap::with_capacity(snap.sccs.len());
            let mut item_to_node: HashMap<ItemId, usize> = HashMap::with_capacity(snap.items.len());

            for i in 0usize..snap.sccs.len()
                invariant nodes.len() == i
                invariant forall k in 0usize..i { nodes[k].idx == k }
            {
                Steps::tick(1u64);
                let s = &snap.sccs[i];
                let is_rec = s.rec_kind != SccRecKind::NonRecursive;
                if is_rec {
                    recursive_scc_count = recursive_scc_count.saturating_add(1usize);
                }
                let mut label = String::from_str("scc#");
                let _ = Display::fmt(&s.scc_id.index(), &mut label);
                if s.is_ghost_scc {
                    label.push_str(" (ghost)");
                }
                scc_to_idx.insert(s.scc_id, i);
                for mi in 0usize..s.members.len() {
                    item_to_node.insert(s.members[mi], i);
                }
                nodes.push(DsmNode {
                    idx: i,
                    name: label,
                    layer: crate_layer,
                    item_count: s.members.len(),
                    open_exec_count: 0usize,
                    ob_count: 0usize,
                    is_recursive_scc: is_rec,
                });
            }

            for i in 0usize..snap.items.len() {
                let it = &snap.items[i];
                if let Option::Some(sidx_ref) = item_to_node.get(&it.item_id) {
                    let sidx = *sidx_ref;
                    if sidx < nodes.len() {
                        let is_open = it.is_open_exec;
                        let obs = it.ob_count;
                        nodes.update(sidx, |n| {
                            if is_open {
                                n.open_exec_count = n.open_exec_count.saturating_add(1usize);
                            }
                            n.ob_count = n.ob_count.saturating_add(obs);
                        });
                    }
                }
            }

            for i in 0usize..snap.call_edges.len() {
                Steps::tick(1u64);
                let e = &snap.call_edges[i];
                if let (Option::Some(fi_ref), Option::Some(ti_ref)) =
                    (item_to_node.get(&e.caller), item_to_node.get(&e.callee))
                {
                    let fi = *fi_ref;
                    let ti = *ti_ref;
                    if fi < nodes.len() && ti < nodes.len() {
                        let is_exec = e.kind.is_exec();
                        let is_ghost = e.kind.is_ghost();
                        record_dsm_edge(
                            &mut cells,
                            nodes.as_slice(),
                            fi,
                            ti,
                            is_exec,
                            is_ghost,
                            false,
                            is_ghost && !is_exec,
                        );
                    }
                }
            }

            for i in 0usize..snap.sccs.len() {
                let s = &snap.sccs[i];
                if let Option::Some(fi_ref) = scc_to_idx.get(&s.scc_id) {
                    let fi = *fi_ref;
                    for di in 0usize..s.dep_sccs.len() {
                        if let Option::Some(ti_ref) = scc_to_idx.get(&s.dep_sccs[di]) {
                            let ti = *ti_ref;
                            if fi < nodes.len() && ti < nodes.len() {
                                let mut already = false;
                                for ci in 0usize..cells.len() {
                                    if cells[ci].from_idx == fi && cells[ci].to_idx == ti {
                                        already = true;
                                        break;
                                    }
                                }
                                if !already {
                                    record_dsm_edge(
                                        &mut cells,
                                        nodes.as_slice(),
                                        fi,
                                        ti,
                                        !s.is_ghost_scc,
                                        s.is_ghost_scc,
                                        false,
                                        s.is_ghost_scc,
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // Sort sparse cells deterministically in ascending `(from_idx, to_idx)` order.
    if cells.len() > 1usize {
        for i in 1usize..cells.len() {
            let mut j = i;
            while j > 0usize
                invariant j <= i && i < cells.len()
                decreases j
            {
                let swap_needed = cells[j].from_idx < cells[j - 1usize].from_idx
                    || (cells[j].from_idx == cells[j - 1usize].from_idx
                        && cells[j].to_idx < cells[j - 1usize].to_idx);
                if swap_needed {
                    cells.swap(j - 1usize, j);
                    j -= 1usize;
                } else {
                    break;
                }
            }
        }
    }

    // Enforce well-formed cell bounds and positive edge counts explicitly.
    let mut valid_cells: Vec<DsmCell> = Vec::with_capacity(cells.len());
    for i in 0usize..cells.len()
        invariant forall c: Nat {
            c < valid_cells.view().len() ==> (
                (valid_cells.view().index_at(c).from_idx as Nat) < nodes.view().len()
                    && (valid_cells.view().index_at(c).to_idx as Nat) < nodes.view().len()
                    && valid_cells.view().index_at(c).total_edges > 0usize
            )
        }
    {
        let cell = cells[i];
        if cell.from_idx < nodes.len() && cell.to_idx < nodes.len() && cell.total_edges > 0usize {
            valid_cells.push(cell);
        }
    }

    let upward_violation_count = count_upward_violations_exact(valid_cells.as_slice());

    DsmMatrix {
        granularity,
        nodes,
        cells: valid_cells,
        upward_violation_count,
        recursive_scc_count,
    }
}

/// Serializes `dsm` into a compact deterministic `JsonValue` embedded directly inside `index.html`.
pub fn render_dsm_json(dsm: &DsmMatrix) -> (val: JsonValue) with Alloc + div
    requires dsm_matrix_well_formed_spec(dsm)
    ensures true
{
    let mut node_arr: Vec<JsonValue> = Vec::with_capacity(dsm.nodes.len());
    for i in 0usize..dsm.nodes.len() {
        let n = &dsm.nodes[i];
        let mut nf: Vec<(String, JsonValue)> = Vec::new();
        nf.push((String::from_str("idx"), JsonValue::Uint(n.idx as u64)));
        nf.push((String::from_str("name"), JsonValue::Str(n.name.clone())));
        nf.push((
            String::from_str("layer"),
            match n.layer {
                Option::Some(l) => JsonValue::Uint(l as u64),
                Option::None => JsonValue::Null,
            },
        ));
        nf.push((
            String::from_str("itemCount"),
            JsonValue::Uint(n.item_count as u64),
        ));
        nf.push((
            String::from_str("openExecCount"),
            JsonValue::Uint(n.open_exec_count as u64),
        ));
        nf.push((String::from_str("obCount"), JsonValue::Uint(n.ob_count as u64)));
        nf.push((
            String::from_str("isRecursiveScc"),
            JsonValue::Bool(n.is_recursive_scc),
        ));
        node_arr.push(JsonValue::Object(nf));
    }

    let mut cell_arr: Vec<JsonValue> = Vec::with_capacity(dsm.cells.len());
    for i in 0usize..dsm.cells.len() {
        let c = &dsm.cells[i];
        let mut cf: Vec<(String, JsonValue)> = Vec::new();
        cf.push((
            String::from_str("fromIdx"),
            JsonValue::Uint(c.from_idx as u64),
        ));
        cf.push((String::from_str("toIdx"), JsonValue::Uint(c.to_idx as u64)));
        cf.push((
            String::from_str("totalEdges"),
            JsonValue::Uint(c.total_edges as u64),
        ));
        cf.push((
            String::from_str("execEdges"),
            JsonValue::Uint(c.exec_edges as u64),
        ));
        cf.push((
            String::from_str("ghostEdges"),
            JsonValue::Uint(c.ghost_edges as u64),
        ));
        cf.push((
            String::from_str("typeUseEdges"),
            JsonValue::Uint(c.type_use_edges as u64),
        ));
        cf.push((
            String::from_str("isUpwardViolation"),
            JsonValue::Bool(c.is_upward_violation),
        ));
        cf.push((
            String::from_str("isProofOnly"),
            JsonValue::Bool(c.is_proof_only),
        ));
        cell_arr.push(JsonValue::Object(cf));
    }

    let mut root: Vec<(String, JsonValue)> = Vec::new();
    root.push((
        String::from_str("granularity"),
        JsonValue::Str(String::from_str(dsm.granularity.as_str())),
    ));
    root.push((
        String::from_str("upwardViolationCount"),
        JsonValue::Uint(dsm.upward_violation_count as u64),
    ));
    root.push((
        String::from_str("recursiveSccCount"),
        JsonValue::Uint(dsm.recursive_scc_count as u64),
    ));
    root.push((String::from_str("nodes"), JsonValue::Array(node_arr)));
    root.push((String::from_str("cells"), JsonValue::Array(cell_arr)));
    JsonValue::Object(root)
}

/// Renders the complete standalone, zero-server static HTML architecture & DSM viewer document
/// (`build/views/index.html`) with inline CSS, interactive SVG/table DSM, SCC cycle highlights,
/// and exact checker-attributed obligation badges (zero external network or server dependencies).
pub fn render_static_index_html(
    snap: &CodeDbSnapshot,
    dsm: &DsmMatrix,
    cfg: &ViewEmitConfig,
) -> (html: String) with Steps + Alloc + div
    requires dsm_matrix_well_formed_spec(dsm)
    ensures !html.is_empty()
{
    let escaped_title = html_escape(cfg.title.as_str());
    let escaped_crate = html_escape(snap.crate_name.as_str());
    let hash_hex = snap.crate_source_hash.to_hex_string();
    let short_hash = hash_hex.as_str().sub_slice(0usize, 12usize);

    let dsm_json_val = render_dsm_json(dsm);
    let dsm_json_raw = json_to_string(&dsm_json_val);
    let dsm_json_safe = escape_json_for_script_tag(dsm_json_raw.as_str());

    let mut out = String::from_str("<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n<meta name=\"viewport\" content=\"width=device-width,initial-scale=1\">\n<title>");
    out.push_str(escaped_title.as_str());
    out.push_str("</title>\n<style>\n");
    out.push_str("body{font-family:ui-monospace,SFMono-Regular,Menlo,monospace;margin:20px;background:#0f172a;color:#e2e8f0}\n");
    out.push_str("h1,h2{color:#f8fafc} .meta{color:#94a3b8;margin-bottom:16px}\n");
    out.push_str(".kpis{display:flex;flex-wrap:wrap;gap:12px;margin-bottom:20px}\n");
    out.push_str(".kpi{background:#1e293b;border:1px solid #334155;border-radius:6px;padding:10px 14px}\n");
    out.push_str(".kpi .val{font-size:1.3em;font-weight:700} .kpi.bad .val{color:#f87171}\n");
    out.push_str("table{border-collapse:collapse;margin:12px 0;font-size:12px}\n");
    out.push_str("th,td{border:1px solid #334155;padding:4px 7px;text-align:left}\n");
    out.push_str("th{background:#1e293b;position:sticky;top:0}\n");
    out.push_str(".dsm-cell{text-align:center;min-width:24px}\n");
    out.push_str(".dsm-diag{background:#1e293b;color:#64748b}\n");
    out.push_str(".dsm-ok{background:#1d4ed8;color:#fff}\n");
    out.push_str(".dsm-proof{background:#047857;color:#d1fae5}\n");
    out.push_str(".dsm-bad{background:#b91c1c;color:#fee2e2;font-weight:700}\n");
    out.push_str(".badge{display:inline-block;padding:1px 6px;border-radius:4px;background:#334155;color:#e2e8f0;margin-right:4px}\n");
    out.push_str(".badge-rec{background:#92400e;color:#fef3c7}\n");
    out.push_str(".badge-cond{background:#7c2d12;color:#ffedd5}\n");
    out.push_str("input[type=search]{background:#1e293b;color:#f8fafc;border:1px solid #475569;padding:6px 10px;border-radius:4px;width:320px;margin-bottom:10px}\n");
    out.push_str("</style>\n</head>\n<body>\n<h1>");
    out.push_str(escaped_title.as_str());
    out.push_str("</h1>\n<div class=\"meta\">crate: <strong>");
    out.push_str(escaped_crate.as_str());
    out.push_str("</strong> | source: <code>");
    out.push_str(short_hash);
    out.push_str("</code> | granularity: <code>");
    out.push_str(dsm.granularity.as_str());
    out.push_str("</code></div>\n");

    // Summary KPI cards
    out.push_str("<div class=\"kpis\">");
    out.push_str("<div class=\"kpi\"><div>Nodes</div><div class=\"val\">");
    let _ = Display::fmt(&dsm.nodes.len(), &mut out);
    out.push_str("</div></div><div class=\"kpi\"><div>DSM Cells</div><div class=\"val\">");
    let _ = Display::fmt(&dsm.cells.len(), &mut out);
    out.push_str("</div></div><div class=\"kpi");
    if dsm.upward_violation_count > 0usize {
        out.push_str(" bad");
    }
    out.push_str("\"><div>Upward Violations</div><div class=\"val\">");
    let _ = Display::fmt(&dsm.upward_violation_count, &mut out);
    out.push_str("</div></div><div class=\"kpi\"><div>Recursive SCCs</div><div class=\"val\">");
    let _ = Display::fmt(&dsm.recursive_scc_count, &mut out);
    out.push_str("</div></div><div class=\"kpi\"><div>Items</div><div class=\"val\">");
    let _ = Display::fmt(&snap.items.len(), &mut out);
    out.push_str("</div></div><div class=\"kpi\"><div>Obligations</div><div class=\"val\">");
    let _ = Display::fmt(&snap.obligations.len(), &mut out);
    out.push_str("</div></div></div>\n");

    // Static DSM matrix container (hydrated inline from embedded JSON + static fallback summary)
    out.push_str("<h2>Dependency Structure Matrix (DSM)</h2>\n<div id=\"dsm-root\"></div>\n");

    // Nodes summary table
    out.push_str("<h2>Nodes</h2>\n<table><thead><tr><th>#</th><th>Name</th><th>Layer</th><th>Items</th><th>Open Exec</th><th>Obligations</th><th>Flags</th></tr></thead><tbody>\n");
    for i in 0usize..dsm.nodes.len() {
        Steps::tick(1u64);
        let n = &dsm.nodes[i];
        let esc_name = html_escape(n.name.as_str());
        out.push_str("<tr><td>");
        let _ = Display::fmt(&n.idx, &mut out);
        out.push_str("</td><td>");
        out.push_str(esc_name.as_str());
        out.push_str("</td><td>");
        match n.layer {
            Option::Some(l) => {
                out.push('L');
                let _ = Display::fmt(&l, &mut out);
            }
            Option::None => out.push('-'),
        }
        out.push_str("</td><td>");
        let _ = Display::fmt(&n.item_count, &mut out);
        out.push_str("</td><td>");
        let _ = Display::fmt(&n.open_exec_count, &mut out);
        out.push_str("</td><td>");
        let _ = Display::fmt(&n.ob_count, &mut out);
        out.push_str("</td><td>");
        if n.is_recursive_scc {
            out.push_str("<span class=\"badge badge-rec\">recursive-scc</span>");
        }
        out.push_str("</td></tr>\n");
    }
    out.push_str("</tbody></table>\n");

    // Optional client-side symbol search table
    if cfg.include_symbol_index {
        out.push_str("<h2>Symbols</h2>\n<input id=\"sym-filter\" type=\"search\" placeholder=\"Filter symbols by path or kind...\">\n");
        out.push_str("<table id=\"sym-table\"><thead><tr><th>ID</th><th>Path</th><th>Kind</th><th>Open Exec</th><th>SCC</th><th>Core Insts</th><th>Obs</th><th>Loc</th></tr></thead><tbody>\n");
        for i in 0usize..snap.items.len() {
            Steps::tick(1u64);
            let it = &snap.items[i];
            let p = views_name_to_string(&it.path);
            let esc_p = html_escape(p.as_str());
            out.push_str("<tr><td>");
            let _ = Display::fmt(&it.item_id.index(), &mut out);
            out.push_str("</td><td><code>");
            out.push_str(esc_p.as_str());
            out.push_str("</code></td><td>");
            out.push_str(it.kind.as_str());
            out.push_str("</td><td>");
            out.push_str(if it.is_open_exec { "yes" } else { "no" });
            out.push_str("</td><td>");
            match it.scc_id {
                Option::Some(sid) => {
                    let _ = Display::fmt(&sid.index(), &mut out);
                    if it.is_recursive {
                        out.push_str(" (rec)");
                    }
                }
                Option::None => out.push('-'),
            }
            out.push_str("</td><td>");
            let _ = Display::fmt(&it.core_inst_count, &mut out);
            out.push_str("</td><td>");
            let _ = Display::fmt(&it.ob_count, &mut out);
            out.push_str("</td><td>");
            let _ = Display::fmt(&it.span.line, &mut out);
            out.push(':');
            let _ = Display::fmt(&it.span.col, &mut out);
            out.push_str("</td></tr>\n");
        }
        out.push_str("</tbody></table>\n");
    }

    // Optional checker-attributed obligations overlay (exact status tokens, never bare `"verified"`)
    if cfg.include_obligations_overlay {
        out.push_str("<h2>Obligations (Checker-Attributed)</h2>\n<table><thead><tr><th>Item</th><th>Label</th><th>Checker Status</th><th>Badges</th><th>Loc</th></tr></thead><tbody>\n");
        for i in 0usize..snap.obligations.len() {
            Steps::tick(1u64);
            let ob = &snap.obligations[i];
            let mut lbl = String::new();
            let _ = ob.label.format_label(&mut lbl);
            let esc_lbl = html_escape(lbl.as_str());
            out.push_str("<tr><td>");
            let _ = Display::fmt(&ob.owner_item.index(), &mut out);
            out.push_str("</td><td><code>");
            out.push_str(esc_lbl.as_str());
            out.push_str("</code></td><td><span class=\"badge\">");
            out.push_str(ob.status.as_str());
            out.push_str("</span></td><td>");
            if ob.is_conditional {
                out.push_str("<span class=\"badge badge-cond\">[conditional]</span>");
            }
            if ob.is_body_dep {
                out.push_str("<span class=\"badge\">[body-dep]</span>");
            }
            out.push_str("</td><td>");
            let _ = Display::fmt(&ob.span.line, &mut out);
            out.push(':');
            let _ = Display::fmt(&ob.span.col, &mut out);
            out.push_str("</td></tr>\n");
        }
        out.push_str("</tbody></table>\n");
    }

    // Embedded DSM JSON + zero-dependency interactive script
    out.push_str("<script id=\"dsm-data\" type=\"application/json\">");
    out.push_str(dsm_json_safe.as_str());
    out.push_str("</script>\n<script>\n(function(){\n");
    out.push_str("const data = JSON.parse(document.getElementById('dsm-data').textContent);\n");
    out.push_str("const root = document.getElementById('dsm-root');\n");
    out.push_str("const cellMap = new Map();\n");
    out.push_str("for (const c of data.cells) cellMap.set(c.fromIdx + ':' + c.toIdx, c);\n");
    out.push_str("const tbl = document.createElement('table');\n");
    out.push_str("const thead = document.createElement('thead');\n");
    out.push_str("const hrow = document.createElement('tr');\n");
    out.push_str("const corner = document.createElement('th'); corner.textContent = 'from \\\\ to'; hrow.appendChild(corner);\n");
    out.push_str("for (const n of data.nodes) { const th = document.createElement('th'); th.textContent = n.idx; th.title = n.name; hrow.appendChild(th); }\n");
    out.push_str("thead.appendChild(hrow); tbl.appendChild(thead);\n");
    out.push_str("const tbody = document.createElement('tbody');\n");
    out.push_str("for (const rowNode of data.nodes) {\n");
    out.push_str("  const tr = document.createElement('tr');\n");
    out.push_str("  const th = document.createElement('th'); th.textContent = rowNode.idx + ': ' + rowNode.name; tr.appendChild(th);\n");
    out.push_str("  for (const colNode of data.nodes) {\n");
    out.push_str("    const td = document.createElement('td'); td.className = 'dsm-cell';\n");
    out.push_str("    const c = cellMap.get(rowNode.idx + ':' + colNode.idx);\n");
    out.push_str("    if (c) {\n");
    out.push_str("      td.textContent = c.totalEdges;\n");
    out.push_str("      td.className += c.isUpwardViolation ? ' dsm-bad' : (c.isProofOnly ? ' dsm-proof' : ' dsm-ok');\n");
    out.push_str("      td.title = rowNode.name + ' -> ' + colNode.name + ' (exec:' + c.execEdges + ', ghost:' + c.ghostEdges + ', type:' + c.typeUseEdges + ')';\n");
    out.push_str("    } else if (rowNode.idx === colNode.idx) {\n");
    out.push_str("      td.textContent = '.'; td.className += ' dsm-diag';\n");
    out.push_str("    }\n");
    out.push_str("    tr.appendChild(td);\n");
    out.push_str("  }\n");
    out.push_str("  tbody.appendChild(tr);\n");
    out.push_str("}\n");
    out.push_str("tbl.appendChild(tbody); root.appendChild(tbl);\n");
    out.push_str("const inp = document.getElementById('sym-filter');\n");
    out.push_str("if (inp) inp.addEventListener('input', function(){\n");
    out.push_str("  const q = inp.value.toLowerCase();\n");
    out.push_str("  const rows = document.querySelectorAll('#sym-table tbody tr');\n");
    out.push_str("  for (const r of rows) r.style.display = r.textContent.toLowerCase().includes(q) ? '' : 'none';\n");
    out.push_str("});\n");
    out.push_str("})();\n</script>\n</body>\n</html>\n");
    out
}

/// Generates and atomically writes the zero-server static HTML architecture viewer bundle under
/// `cfg.out_dir` (`<out_dir>/index.html`).
pub fn emit_static_views(
    snap: &CodeDbSnapshot,
    q: &Queries,
    cfg: &ViewEmitConfig,
) -> (res: Result<ViewEmitReport, OsError>) with World + Steps + Alloc + div
    ensures match &res {
        Result::Ok(rep) => rep.total_bytes > 0u64,
        Result::Err(_) => true,
    }
{
    let dsm = build_dsm_matrix(snap, q, cfg.granularity);
    let html = render_static_index_html(snap, &dsm, cfg);
    create_dir_all(cfg.out_dir.as_str())?;
    let mut out_path = cfg.out_dir.clone();
    out_path.push_str("/");
    out_path.push_str(STATIC_VIEW_INDEX_FILENAME);
    let html_bytes = html.as_bytes();
    let digest = blake3_hash(html_bytes);
    write_atomic(out_path.as_str(), html_bytes)?;
    Result::Ok(ViewEmitReport {
        index_html_path: out_path,
        total_bytes: html_bytes.len() as u64,
        node_count: dsm.nodes.len(),
        cell_count: dsm.cells.len(),
        upward_violations: dsm.upward_violation_count,
        content_digest: digest,
    })
}

// ---- Architectural Layer & DSM Invariant Laws -------------------------------------------------------

/// Proof-check-only `[proof] tactics` edges are NEVER flagged as upward architectural violations.
#[simp]
pub law proof_only_edge_never_upward_violation(from_layer: Option<u8>, to_layer: Option<u8>)
    ensures !is_upward_layer_violation(from_layer, to_layer, true)
    by crush([is_upward_layer_violation]);

/// Downward or same-layer crate edges (`from_layer >= to_layer`) are never upward violations.
#[simp]
pub law downward_layer_edge_never_violation(fl: u8, tl: u8, is_proof_only: bool)
    requires fl >= tl
    ensures !is_upward_layer_violation(Option::Some(fl), Option::Some(tl), is_proof_only)
    by crush([is_upward_layer_violation]);

/// Any non-proof-only code edge from a lower architectural layer to a higher layer (`fl < tl`)
/// is ALWAYS flagged as an upward violation.
#[simp]
pub law upward_code_edge_always_flagged(fl: u8, tl: u8)
    requires fl < tl
    ensures is_upward_layer_violation(Option::Some(fl), Option::Some(tl), false)
    by crush([is_upward_layer_violation]);

/// The count of upward-violation cells in any sparse DSM is bounded by total cell count.
pub law dsm_upward_violations_bounded(cells: Seq<DsmCell>)
    ensures dsm_upward_violation_count_spec(cells) <= cells.len()
    decreases cells.len()
{
    if cells.len() == 0 {
        by crush([dsm_upward_violation_count_spec])
    } else {
        let tail = cells.subrange(1, cells.len());
        dsm_upward_violations_bounded(tail);
        by crush([dsm_upward_violation_count_spec])
    }
}
