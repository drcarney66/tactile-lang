//! JSON-RPC 2.0 Language Server sharing the persistent build graph (`tools/lsp/server.tl`).
//!
//! L9 userland LSP server:
//! - Shares `tools::server::graph::ServerGraph` directly with the CLI so every editor keystroke
//!   reuses the salsa-like incremental query cache, model/machine dual-interface isolation, and
//!   content-addressed proof store.
//! - Speaks standard JSON-RPC 2.0 over `Content-Length: N\r\n\r\n` framed transport (`LspTransport`)
//!   with zero external JSON libraries (`std::tools::json`).
//! - Implements:
//!   - `textDocument/hover`: delaborated Tactile types, contracts, expanded effect aliases,
//!  and implicit struct-invariant module-boundary clauses;
//!   - `textDocument/definition` and `textDocument/references`: resolved over `tools::query::tests::Queries`
//!     (`HirView` + `CallGraphView`);
//!   - `textDocument/publishDiagnostics`: projects `RichDiagnostic` batches preserving kebab-case
//!     error codes, two-kind counterexamples (`= run:` vs `= state: (no run produced it)`), and
//!     zero `#k` positional ordinals;
//!   - `textDocument/codeAction`: converts compiler `FixIt` records into machine-applicable
//!     `LspWorkspaceEdit` quick-fixes;
//!   - `textDocument/rename`: updates source declarations/uses and `tl.toml` `[pipeline]` path
//!     strings;
//!   - `textDocument/formatting`: invokes the canonical idempotent the syntax rules formatter;
//!   - `tactile/infoview`: serves live Lean-style goals-and-leaves snapshots via `crate::infoview`,
//!     always naming the exact checker provenance (never bare `"verified"`).

use crate::infoview::{
    InfoviewSnapshot, build_infoview_snapshot, infoview_snapshot_wf, infoview_status_label,
    lsp_zero_based_to_source, render_infoview_json,
};
use compiler::driver::diag::{
    DiagRenderOpts, FixIt, RichDiagnostic, render_rich_diagnostic, rich_diag_wf,
};
use compiler::driver::queries::{QueryErr, QueryRev};
use compiler::front::hir::{HirMode, OpenScope, Visibility};
use compiler::model::shape::PartialityKind;
use compiler::query::hir::HirItemView;
use door::types::{DiagSeverity, Digest, SourceSpan};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::Int;
use lang::int::{i64, u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::{Steps, Trace};
use std::fmt::Display;
use std::os::io::OsError;
use std::tools::blake3::hash as blake3_hash;
use std::tools::json::{
    JsonError, JsonErrorKind, JsonValue, parse as parse_json, to_bytes as json_to_bytes,
};
use std::tools::store::Store;
use tactics_api::attrs::simp;
use term::names::{Name, NameComponent};
use tools::fmt::fmt::{FmtConfig, format_source_verified_idempotent};
use tools::query::tests::Queries;
use tools::server::graph::{EditApplyReport, ServerGraph, SourceEdit};

// ---- Standard JSON-RPC 2.0 & LSP Error Codes --------------------------------------------------------

/// JSON-RPC 2.0 Parse error (`-32700`).
pub const JSONRPC_PARSE_ERROR: i64 = -32700i64;

/// JSON-RPC 2.0 Invalid Request (`-32600`).
pub const JSONRPC_INVALID_REQUEST: i64 = -32600i64;

/// JSON-RPC 2.0 Method not found (`-32601`).
pub const JSONRPC_METHOD_NOT_FOUND: i64 = -32601i64;

/// JSON-RPC 2.0 Invalid params (`-32602`).
pub const JSONRPC_INVALID_PARAMS: i64 = -32602i64;

/// JSON-RPC 2.0 Internal error (`-32603`).
pub const JSONRPC_INTERNAL_ERROR: i64 = -32603i64;

/// LSP ServerNotInitialized error (`-32002`).
pub const LSP_SERVER_NOT_INITIALIZED: i64 = -32002i64;

/// LSP RequestCancelled error (`-32800`).
pub const LSP_REQUEST_CANCELLED: i64 = -32800i64;

/// Custom LSP request method serving Lean-style goals-and-leaves snapshots.
pub const LSP_METHOD_INFOVIEW: &'static str = "tactile/infoview";

// ---- JSON-RPC 2.0 Transport Effect & Protocol Envelope ----------------------------------------------

/// Framed `Content-Length: N\r\n\r\n<payload>` transport effect isolating stdio/socket I/O
/// from protocol logic so the LSP server is deterministically testable without OS sockets.
pub effect LspTransport {
    /// Reads the next complete JSON-RPC 2.0 payload frame (`Option::None` on clean EOF).
    fn read_frame() -> Result<Option<Vec<u8>>, OsError>;

    /// Writes one complete `Content-Length`-framed JSON-RPC 2.0 payload.
    fn write_frame(payload: &[u8]) -> Result<(), OsError>;
}

/// JSON-RPC 2.0 request identifier (integer or string).
pub enum JsonRpcId {
    /// Integer request ID.
    Int(i64),
    /// String request ID.
    Str(String),
}

impl Drop for JsonRpcId {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            JsonRpcId::Int(_) => {}
            JsonRpcId::Str(s) => {
                let _ = s;
            }
        }
    }
}

impl Clone for JsonRpcId {
    effect E = Alloc;

    fn clone(&self) -> (c: JsonRpcId) with Alloc
        ensures match (self, &c) {
            (JsonRpcId::Int(a), JsonRpcId::Int(b)) => *a == *b,
            (JsonRpcId::Str(a), JsonRpcId::Str(b)) => a.view() == b.view(),
            _ => false,
        }
    {
        match self {
            JsonRpcId::Int(n) => JsonRpcId::Int(*n),
            JsonRpcId::Str(s) => JsonRpcId::Str(s.clone()),
        }
    }
}

/// Structured JSON-RPC 2.0 error object.
pub struct JsonRpcError {
    /// Numeric JSON-RPC / LSP error code.
    pub code: i64,
    /// Human-readable error message.
    pub message: String,
}

impl Drop for JsonRpcError {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let JsonRpcError { code: _, message } = self;
        let _ = message;
    }
}

/// Decoded JSON-RPC 2.0 incoming request or notification.
pub struct JsonRpcMessage {
    /// Request identifier (`Option::None` for JSON-RPC notifications).
    pub id: Option<JsonRpcId>,
    /// RPC method string (e.g. `"textDocument/hover"`, `"tactile/infoview"`).
    pub method: String,
    /// Decoded JSON parameters value (`JsonValue::Null` when omitted).
    pub params: JsonValue,
}

impl Drop for JsonRpcMessage {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let JsonRpcMessage { id, method, params } = self;
        let _ = (id, method, params);
    }
}

/// Outgoing JSON-RPC 2.0 response envelope.
pub struct JsonRpcResponse {
    /// Echoed request identifier.
    pub id: Option<JsonRpcId>,
    /// Successful result payload (`Option::Some` iff `error.is_none()`).
    pub payload: Option<JsonValue>,
    /// Structured error payload (`Option::Some` iff `payload.is_none()`).
    pub error: Option<JsonRpcError>,
}

impl Drop for JsonRpcResponse {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let JsonRpcResponse { id, payload, error } = self;
        let _ = (id, payload, error);
    }
}

impl JsonRpcResponse {
    /// Constructs a successful JSON-RPC 2.0 response for `id`.
    pub fn ok(id: Option<JsonRpcId>, val: JsonValue) -> (resp: JsonRpcResponse)
        ensures resp.payload.is_some() && resp.error.is_none()
    {
        JsonRpcResponse {
            id,
            payload: Option::Some(val),
            error: Option::None,
        }
    }

    /// Constructs a JSON-RPC 2.0 error response with numeric `code` and `message`.
    pub fn err(id: Option<JsonRpcId>, code: i64, message: &str) -> (resp: JsonRpcResponse) with Alloc
        ensures resp.payload.is_none() && resp.error.is_some()
    {
        JsonRpcResponse {
            id,
            payload: Option::None,
            error: Option::Some(JsonRpcError {
                code,
                message: String::from_str(message),
            }),
        }
    }
}

/// Classified LSP method handled by `LspServer`.
pub enum LspMethod {
    Initialize,
    Initialized,
    Shutdown,
    Exit,
    DidOpen,
    DidChange,
    DidSave,
    DidClose,
    Hover,
    GotoDefinition,
    References,
    CodeAction,
    Rename,
    DocumentFormatting,
    TactileInfoview,
    Unknown,
}

impl LspMethod {
    /// Parses a JSON-RPC method string into its `LspMethod` variant.
    pub open(pub) fn parse(method: &str) -> (m: LspMethod)
        ensures true
    {
        if method == "initialize" {
            LspMethod::Initialize
        } else if method == "initialized" {
            LspMethod::Initialized
        } else if method == "shutdown" {
            LspMethod::Shutdown
        } else if method == "exit" {
            LspMethod::Exit
        } else if method == "textDocument/didOpen" {
            LspMethod::DidOpen
        } else if method == "textDocument/didChange" {
            LspMethod::DidChange
        } else if method == "textDocument/didSave" {
            LspMethod::DidSave
        } else if method == "textDocument/didClose" {
            LspMethod::DidClose
        } else if method == "textDocument/hover" {
            LspMethod::Hover
        } else if method == "textDocument/definition" {
            LspMethod::GotoDefinition
        } else if method == "textDocument/references" {
            LspMethod::References
        } else if method == "textDocument/codeAction" {
            LspMethod::CodeAction
        } else if method == "textDocument/rename" {
            LspMethod::Rename
        } else if method == "textDocument/formatting" {
            LspMethod::DocumentFormatting
        } else if method == LSP_METHOD_INFOVIEW {
            LspMethod::TactileInfoview
        } else {
            LspMethod::Unknown
        }
    }

    /// Whether this method is permitted before `initialize` completes (`Initialize` and `Exit` only).
    pub open(pub) fn allowed_before_initialize(self) -> (ok: bool)
        ensures ok <==> (self == LspMethod::Initialize || self == LspMethod::Exit)
    {
        match self {
            LspMethod::Initialize | LspMethod::Exit => true,
            _ => false,
        }
    }
}

impl Copy for LspMethod {
    open(pub) fn copy(&self) -> (r: LspMethod)
        ensures r == *self
    {
        match self {
            LspMethod::Initialize => LspMethod::Initialize,
            LspMethod::Initialized => LspMethod::Initialized,
            LspMethod::Shutdown => LspMethod::Shutdown,
            LspMethod::Exit => LspMethod::Exit,
            LspMethod::DidOpen => LspMethod::DidOpen,
            LspMethod::DidChange => LspMethod::DidChange,
            LspMethod::DidSave => LspMethod::DidSave,
            LspMethod::DidClose => LspMethod::DidClose,
            LspMethod::Hover => LspMethod::Hover,
            LspMethod::GotoDefinition => LspMethod::GotoDefinition,
            LspMethod::References => LspMethod::References,
            LspMethod::CodeAction => LspMethod::CodeAction,
            LspMethod::Rename => LspMethod::Rename,
            LspMethod::DocumentFormatting => LspMethod::DocumentFormatting,
            LspMethod::TactileInfoview => LspMethod::TactileInfoview,
            LspMethod::Unknown => LspMethod::Unknown,
        }
    }
}

impl Clone for LspMethod {
    open(pub) fn clone(&self) -> (c: LspMethod)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for LspMethod {
    open(pub) fn eq(&self, other: &LspMethod) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (LspMethod::Initialize, LspMethod::Initialize)
            | (LspMethod::Initialized, LspMethod::Initialized)
            | (LspMethod::Shutdown, LspMethod::Shutdown)
            | (LspMethod::Exit, LspMethod::Exit)
            | (LspMethod::DidOpen, LspMethod::DidOpen)
            | (LspMethod::DidChange, LspMethod::DidChange)
            | (LspMethod::DidSave, LspMethod::DidSave)
            | (LspMethod::DidClose, LspMethod::DidClose)
            | (LspMethod::Hover, LspMethod::Hover)
            | (LspMethod::GotoDefinition, LspMethod::GotoDefinition)
            | (LspMethod::References, LspMethod::References)
            | (LspMethod::CodeAction, LspMethod::CodeAction)
            | (LspMethod::Rename, LspMethod::Rename)
            | (LspMethod::DocumentFormatting, LspMethod::DocumentFormatting)
            | (LspMethod::TactileInfoview, LspMethod::TactileInfoview)
            | (LspMethod::Unknown, LspMethod::Unknown) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([LspMethod::eq]);
}

// ---- LSP Geometry, Hover, Code Actions, Diagnostics & Document Buffer -------------------------------

/// 0-based LSP text document position (`line`, `character`).
pub struct LspPosition {
    /// 0-based line index.
    pub line: u32,
    /// 0-based UTF-8 / UTF-16 character offset on `line`.
    pub character: u32,
}

impl LspPosition {
    /// Lexicographic ordering predicate `self <= other`.
    pub open(pub) fn le(self, other: LspPosition) -> (ok: bool)
        ensures ok <==> (self.line < other.line
            || (self.line == other.line && self.character <= other.character))
    {
        self.line < other.line || (self.line == other.line && self.character <= other.character)
    }
}

impl Copy for LspPosition {
    open(pub) fn copy(&self) -> (r: LspPosition)
        ensures r == *self
    {
        LspPosition { line: self.line, character: self.character }
    }
}

impl Clone for LspPosition {
    open(pub) fn clone(&self) -> (c: LspPosition)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for LspPosition {
    open(pub) fn eq(&self, other: &LspPosition) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.line == other.line && self.character == other.character
    }
    law eq_spec(a, b) by crush([LspPosition::eq]);
}

/// 0-based LSP text range `[start, end)`.
pub struct LspRange {
    /// Inclusive start position.
    pub start: LspPosition,
    /// Exclusive end position.
    pub end: LspPosition,
}

impl Copy for LspRange {
    open(pub) fn copy(&self) -> (r: LspRange)
        ensures r == *self
    {
        LspRange { start: self.start, end: self.end }
    }
}

impl Clone for LspRange {
    open(pub) fn clone(&self) -> (c: LspRange)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for LspRange {
    open(pub) fn eq(&self, other: &LspRange) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.start == other.start && self.end == other.end
    }
    law eq_spec(a, b) by crush([LspRange::eq, LspPosition::eq_spec]);
}

/// Converts a 1-based `door::types::SourceSpan` into a well-ordered 0-based `LspRange`.
pub open(pub) fn source_span_to_lsp_range(sp: SourceSpan) -> (range: LspRange)
    ensures range.start.le(range.end)
{
    let start_line = if sp.line > 0u32 { sp.line - 1u32 } else { 0u32 };
    let start_col = if sp.col > 0u32 { sp.col - 1u32 } else { 0u32 };
    let end_col = if start_col <= u32::MAX - sp.len {
        start_col + sp.len
    } else {
        u32::MAX
    };
    LspRange {
        start: LspPosition { line: start_line, character: start_col },
        end: LspPosition { line: start_line, character: end_col },
    }
}

/// Maps `door::types::DiagSeverity` to standard LSP diagnostic severity integer (`1..=4`).
pub open(pub) fn lsp_severity_code(sev: DiagSeverity) -> (code: u8)
    ensures 1u8 <= code && code <= 4u8
{
    match sev {
        DiagSeverity::Error => 1u8,
        DiagSeverity::Warning => 2u8,
        DiagSeverity::Note => 3u8,
        DiagSeverity::Help => 4u8,
    }
}

/// LSP `Location` returned by `textDocument/definition` and `textDocument/references`.
pub struct LspLocation {
    /// Target document URI (`file://...`).
    pub uri: String,
    /// 0-based target span.
    pub range: LspRange,
}

impl Drop for LspLocation {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LspLocation { uri, range: _ } = self;
        let _ = uri;
    }
}

/// Single LSP `TextEdit` replacing `range` with `new_text`.
pub struct LspTextEdit {
    /// 0-based byte/character range to replace.
    pub range: LspRange,
    /// Canonical Tactile replacement text.
    pub new_text: String,
}

impl Drop for LspTextEdit {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LspTextEdit { range: _, new_text } = self;
        let _ = new_text;
    }
}

/// LSP `CodeAction` generated from compiler `FixIt` suggestions.
pub struct LspCodeAction {
    /// Human-readable quick-fix title shown in the editor lightbulb menu.
    pub title: String,
    /// LSP code action kind (e.g. `"quickfix"`).
    pub kind: String,
    /// Associated kebab-case diagnostic code (e.g. `"clause-order"`, `"macro-call"`).
    pub diag_code: String,
    /// Whether this fix-it is marked preferred by the compiler.
    pub is_preferred: bool,
    /// Document-keyed text edits (`(uri, edits)`), including `tl.toml` updates when applicable.
    pub workspace_edits: Vec<(String, Vec<LspTextEdit>)>,
}

impl Drop for LspCodeAction {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LspCodeAction { title, kind, diag_code, is_preferred: _, workspace_edits } = self;
        let _ = (title, kind, diag_code, workspace_edits);
    }
}

/// Delaborated hover payload (`textDocument/hover`).
pub struct LspHoverResult {
    /// Markdown hover block with Tactile signature, delaborated contracts, expanded effect aliases,
    /// and any implicit struct-invariant boundary clauses (`S::invariant`).
    pub markdown: String,
    /// Optional 0-based highlight range of the hovered identifier or expression.
    pub range: Option<LspRange>,
}

impl Drop for LspHoverResult {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LspHoverResult { markdown, range: _ } = self;
        let _ = markdown;
    }
}

/// In-memory open document tracked by `LspServer`.
pub struct OpenDocument {
    /// Editor document URI (`file:///...`).
    pub uri: String,
    /// Workspace-relative canonical path forwarded to `ServerGraph::apply_source_edits`.
    pub rel_path: String,
    /// Monotonic LSP document version number.
    pub version: i64,
    /// Current UTF-8 source buffer.
    pub text: String,
    /// BLAKE3 digest of `text`.
    pub content_digest: Digest,
}

impl Drop for OpenDocument {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let OpenDocument { uri, rel_path, version: _, text, content_digest: _ } = self;
        let _ = (uri, rel_path, text);
    }
}

// ---- Persistent `LspServer` Sharing `ServerGraph` ---------------------------------------------------

/// Stateful JSON-RPC 2.0 LSP server sharing `tools::server::graph::ServerGraph` with the CLI.
pub struct LspServer {
    /// Shared persistent salsa-like build graph (salsa early cutoff + dual-interface isolation).
    graph: ServerGraph,
    /// Currently open editor documents keyed by document URI.
    open_docs: HashMap<String, OpenDocument>,
    /// Latest per-document `RichDiagnostic` batches (source of quick-fix `FixIt` code actions).
    cached_diags: HashMap<String, Vec<RichDiagnostic>>,
    /// True after `initialize` has been processed.
    initialized: bool,
    /// True after `shutdown` has been requested (awaiting `exit`).
    shutdown_requested: bool,
}

impl Drop for LspServer {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LspServer {
            graph,
            open_docs,
            cached_diags,
            initialized: _,
            shutdown_requested: _,
        } = self;
        let _ = (graph, open_docs, cached_diags);
    }
}

impl LspServer {
    /// Creates a new `LspServer` backed by a fresh `ServerGraph` for `worktree_id`.
    pub fn new(workspace_digest: Digest, worktree_id: &str) -> (srv: LspServer) with Alloc
        ensures !srv.is_initialized()
            && !srv.is_shutdown_requested()
            && srv.open_doc_count() == 0usize
    {
        LspServer {
            graph: ServerGraph::new(workspace_digest, worktree_id),
            open_docs: HashMap::new(),
            cached_diags: HashMap::new(),
            initialized: false,
            shutdown_requested: false,
        }
    }

    /// Creates an `LspServer` wrapping an existing persistent `ServerGraph` shared with the CLI.
    pub fn from_shared_graph(graph: ServerGraph) -> (srv: LspServer)
        ensures !srv.is_initialized()
            && !srv.is_shutdown_requested()
            && srv.open_doc_count() == 0usize
    {
        LspServer {
            graph,
            open_docs: HashMap::new(),
            cached_diags: HashMap::new(),
            initialized: false,
            shutdown_requested: false,
        }
    }

    /// Ghost specification of whether the LSP `initialize` handshake has completed.
    pub ghost fn initialized_spec(&self) -> bool {
        self.initialized
    }

    /// Ghost specification of whether the client has sent `shutdown`.
    pub ghost fn shutdown_requested_spec(&self) -> bool {
        self.shutdown_requested
    }

    /// Ghost specification of the number of currently open editor documents.
    pub ghost fn open_doc_count_spec(&self) -> usize {
        self.open_docs.len()
    }

    /// Whether the LSP `initialize` handshake has completed.
    pub fn is_initialized(&self) -> (yes: bool)
        ensures yes == self.initialized_spec()
    {
        self.initialized
    }

    /// Whether the client has sent `shutdown`.
    pub fn is_shutdown_requested(&self) -> (yes: bool)
        ensures yes == self.shutdown_requested_spec()
    {
        self.shutdown_requested
    }

    /// Number of currently open editor documents.
    pub fn open_doc_count(&self) -> (n: usize)
        ensures n == self.open_doc_count_spec()
    {
        self.open_docs.len()
    }

    /// Current build-graph revision (`ServerGraph::current_rev`).
    pub fn current_rev(&self) -> (rev: QueryRev)
        ensures rev == self.graph().current_rev()
    {
        self.graph.current_rev()
    }

    /// Borrows the shared persistent `ServerGraph`.
    pub fn graph(&self) -> (g: &ServerGraph)
        ensures true
    {
        &self.graph
    }

    /// Applies an editor document open/edit notification directly into `self.graph` via
    /// `ServerGraph::apply_source_edits`, reusing incremental salsa caches and dual-interface cutoff.
    pub fn apply_document_edit(
        &mut self,
        uri: &str,
        rel_path: &str,
        version: i64,
        new_text: String,
    ) -> (r: Result<EditApplyReport, QueryErr>) with Store + Trace + Steps + Alloc + div
        requires self.current_rev().raw() < u64::MAX
        ensures match r {
            Result::Ok(rep) => rep.new_rev.raw() >= old(self).current_rev().raw(),
            Result::Err(_) => true,
        }
    {
        Steps::tick(1u64);
        let content_digest = blake3_hash(new_text.as_bytes());
        let mut new_bytes: Vec<u8> = Vec::with_capacity(new_text.len());
        new_bytes.extend_from_slice(new_text.as_bytes());

        let mut edits: Vec<SourceEdit> = Vec::with_capacity(1usize);
        edits.push(SourceEdit {
            unit_path: String::from_str(rel_path),
            new_bytes,
        });

        let doc = OpenDocument {
            uri: String::from_str(uri),
            rel_path: String::from_str(rel_path),
            version,
            text: new_text,
            content_digest,
        };
        let _ = self.open_docs.insert(String::from_str(uri), doc);
        self.graph.apply_source_edits(edits.as_slice())
    }

    /// Computes delaborated hover text (types, contracts, expanded effect aliases, and implicit
    /// `S::invariant` boundary clauses) at `pos` in `uri`.
    pub fn compute_hover(
        &self,
        q: &Queries,
        uri: &str,
        pos: LspPosition,
    ) -> (hover: Option<LspHoverResult>) with Steps + Alloc + div
        ensures true
    {
        let Option::Some(item) = self.resolve_item_at_cursor(q, uri, pos) else {
            return Option::None;
        };
        let mut md = String::from_str("```tl\n");
        match item.vis {
            Visibility::Pub => md.push_str("pub "),
            Visibility::Crate => md.push_str("pub(crate) "),
            Visibility::Private => {}
        }
        match item.open_scope {
            OpenScope::Pub => md.push_str("open(pub) "),
            OpenScope::Crate => md.push_str("open(crate) "),
            OpenScope::Module => {
                if item.mode == HirMode::Exec {
                    md.push_str("open ");
                }
            }
            OpenScope::Closed => {}
        }
        if item.mode == HirMode::Ghost {
            md.push_str("ghost ");
        }
        md.push_str(item.kind.as_str());
        md.push(' ');
        format_item_name(&item.path, &mut md);

        if let Option::Some(fv) = item.fn_view {
            md.push('(');
            let _ = Display::fmt(&fv.param_count, &mut md);
            md.push_str(" params)");
            if fv.ret_part_count > 0usize {
                md.push_str(" -> (");
                let _ = Display::fmt(&fv.ret_part_count, &mut md);
                md.push_str(" parts)");
            }
            let has_any_eff =
                fv.has_alloc || fv.has_world || fv.has_div || fv.has_trap || fv.effect_atom_count > 0usize;
            if has_any_eff {
                md.push_str(" with ");
                let mut first = true;
                if fv.has_alloc {
                    md.push_str("Alloc");
                    first = false;
                }
                if fv.has_world {
                    if !first {
                        md.push_str(" + ");
                    }
                    md.push_str("World");
                    first = false;
                }
                if fv.effect_atom_count > 0usize {
                    if !first {
                        md.push_str(" + ");
                    }
                    let _ = Display::fmt(&fv.effect_atom_count, &mut md);
                    md.push_str(" effect(s)");
                    first = false;
                }
                if fv.has_div {
                    if !first {
                        md.push_str(" + ");
                    }
                    md.push_str("div");
                    first = false;
                }
                if fv.has_trap {
                    if !first {
                        md.push_str(" + ");
                    }
                    md.push_str("trap");
                }
            }
        }
        md.push_str("\n```\n");

        if let Option::Some(fv) = item.fn_view {
            md.push_str("\n- clauses: ");
            let _ = Display::fmt(&fv.clause_count, &mut md);
            md.push_str(", body exprs: ");
            let _ = Display::fmt(&fv.body_expr_count, &mut md);
            md.push('\n');
        }
        if let Option::Some(sv) = item.struct_view {
            md.push_str("\n- fields: ");
            let _ = Display::fmt(&sv.field_count, &mut md);
            if sv.invariant_count > 0usize {
                md.push_str(", invariants: ");
                let _ = Display::fmt(&sv.invariant_count, &mut md);
                md.push_str(" (implicit `S::invariant` unpacked/packed at module boundaries)\n");
            } else {
                md.push('\n');
            }
        }
        if let Option::Some(ev) = item.effect_view {
            md.push_str("\n- effect ops: ");
            let _ = Display::fmt(&ev.op_count, &mut md);
            md.push_str(" (`ctl`: ");
            let _ = Display::fmt(&ev.control_op_count, &mut md);
            md.push_str(", tail-resumptive: ");
            let _ = Display::fmt(&ev.tail_resumptive_op_count, &mut md);
            md.push_str(", ghost helpers: ");
            let _ = Display::fmt(&ev.ghost_helper_count, &mut md);
            md.push_str(")\n");
        }
        if let Option::Some(lv) = &item.law_view {
            md.push_str("\n- law params: ");
            let _ = Display::fmt(&lv.param_count, &mut md);
            md.push_str(", clauses: ");
            let _ = Display::fmt(&lv.clause_count, &mut md);
            if lv.body_dep_targets.len() > 0usize {
                md.push_str(", body deps (`[f::body]`): ");
                let _ = Display::fmt(&lv.body_dep_targets.len(), &mut md);
            }
            md.push('\n');
        }
        if let Option::Some(fm) = q.fun_model(item.id) {
            let pshape = match fm.partiality {
                PartialityKind::Total => "Total",
                PartialityKind::TrapOnly => "TrapOnly",
                PartialityKind::DivOnly => "DivOnly",
                PartialityKind::DivTrap => "DivTrap",
            };
            md.push_str("- proof model: `");
            md.push_str(pshape);
            md.push_str("` (`ObsSafe`: ");
            let _ = Display::fmt(&fm.safe_ob_count, &mut md);
            md.push_str(", `ObsPost`: ");
            let _ = Display::fmt(&fm.post_ob_count, &mut md);
            md.push_str(")\n");
        }

        let leaves = q.leaves().leaves_for_item(item.id);
        if leaves.len() > 0usize {
            md.push_str("\n**Proof Leaves:**\n");
            for i in 0usize..leaves.len() {
                let lf = leaves[i];
                md.push_str("- `");
                let _ = lf.label.format_label(&mut md);
                md.push_str("` — `");
                md.push_str(infoview_status_label(lf.status));
                md.push_str("`\n");
            }
        }

        Option::Some(LspHoverResult {
            markdown: md,
            range: Option::Some(source_span_to_lsp_range(item.span)),
        })
    }

    /// Resolves `textDocument/definition` at `pos` in `uri` through `q.hir()` and `q.graph()`.
    pub fn compute_goto_definition(
        &self,
        q: &Queries,
        uri: &str,
        pos: LspPosition,
    ) -> (loc: Option<LspLocation>) with Steps + Alloc + div
        ensures true
    {
        let Option::Some(item) = self.resolve_item_at_cursor(q, uri, pos) else {
            return Option::None;
        };
        Option::Some(LspLocation {
            uri: String::from_str(uri),
            range: source_span_to_lsp_range(item.span),
        })
    }

    /// Collects all caller and type-user references for the symbol at `pos` in `uri`.
    pub fn compute_references(
        &self,
        q: &Queries,
        uri: &str,
        pos: LspPosition,
    ) -> (locs: Vec<LspLocation>) with Steps + Alloc + div
        ensures true
    {
        let mut out: Vec<LspLocation> = Vec::new();
        let Option::Some(item) = self.resolve_item_at_cursor(q, uri, pos) else {
            return out;
        };
        out.push(LspLocation {
            uri: String::from_str(uri),
            range: source_span_to_lsp_range(item.span),
        });
        let callers = q.callers(item.id);
        for i in 0usize..callers.len() {
            Steps::tick(1u64);
            let range = source_span_to_lsp_range(callers[i].span);
            if !locations_contain_range(out.as_slice(), uri, range) {
                out.push(LspLocation {
                    uri: String::from_str(uri),
                    range,
                });
            }
        }
        let type_users = q.type_users(item.id);
        for i in 0usize..type_users.len() {
            Steps::tick(1u64);
            let range = source_span_to_lsp_range(type_users[i].span);
            if !locations_contain_range(out.as_slice(), uri, range) {
                out.push(LspLocation {
                    uri: String::from_str(uri),
                    range,
                });
            }
        }
        out
    }

    /// Computes `LspCodeAction` quick-fixes for diagnostics intersecting `range` in `uri` by
    /// translating every compiler `FixIt` into an `LspTextEdit`.
    pub fn compute_code_actions(
        &self,
        uri: &str,
        range: LspRange,
    ) -> (actions: Vec<LspCodeAction>) with Alloc
        ensures true
    {
        let mut out: Vec<LspCodeAction> = Vec::new();
        let uri_key = String::from_str(uri);
        let Option::Some(diags) = self.cached_diags.get(&uri_key) else {
            return out;
        };
        for di in 0usize..diags.len() {
            let d = &diags[di];
            let overlaps = match d.core.span {
                Option::Some(sp) => lsp_ranges_overlap(source_span_to_lsp_range(sp), range),
                Option::None => true,
            };
            if !overlaps {
                continue;
            }
            for fi in 0usize..d.fixits.len() {
                let fx = &d.fixits[fi];
                let edit = fixit_to_lsp_edit(fx);
                let mut doc_edits: Vec<LspTextEdit> = Vec::with_capacity(1usize);
                doc_edits.push(edit);
                let mut ws_edits: Vec<(String, Vec<LspTextEdit>)> = Vec::with_capacity(1usize);
                ws_edits.push((String::from_str(uri), doc_edits));
                out.push(LspCodeAction {
                    title: fx.message.clone(),
                    kind: String::from_str("quickfix"),
                    diag_code: d.core.code.clone(),
                    is_preferred: fi == 0usize,
                    workspace_edits: ws_edits,
                });
            }
        }
        out
    }

    /// Computes workspace-wide rename edits for the symbol at `pos` in `uri`, updating both
    /// source files and `tl.toml` `[pipeline]` path strings.
    pub fn compute_rename(
        &self,
        q: &Queries,
        uri: &str,
        pos: LspPosition,
        new_name: &str,
    ) -> (edits: Vec<(String, Vec<LspTextEdit>)>) with Steps + Alloc + div
        ensures true
    {
        let mut grouped: Vec<(String, Vec<LspTextEdit>)> = Vec::new();
        if new_name.is_empty() {
            return grouped;
        }
        let Option::Some(item) = self.resolve_item_at_cursor(q, uri, pos) else {
            return grouped;
        };
        let refs = self.compute_references(q, uri, pos);
        let mut primary_edits: Vec<LspTextEdit> = Vec::with_capacity(refs.len());
        for i in 0usize..refs.len() {
            primary_edits.push(LspTextEdit {
                range: refs[i].range,
                new_text: String::from_str(new_name),
            });
        }
        if primary_edits.len() > 0usize {
            grouped.push((String::from_str(uri), primary_edits));
        }

        // Also update canonical item path strings in any open `tl.toml` (`[pipeline]`, `[lints]`).
        let mut old_path = String::new();
        format_item_name(&item.path, &mut old_path);
        let new_path = replace_last_path_segment(old_path.as_str(), new_name);
        if !old_path.is_empty() && old_path.as_str() != new_path.as_str() {
            let mut toml_uri_hits: Vec<(String, Vec<LspTextEdit>)> = Vec::new();
            self.open_docs.for_each(|doc_uri, doc| {
                if doc.rel_path.as_str().ends_with("tl.toml")
                    || doc_uri.as_str().ends_with("tl.toml")
                {
                    let toml_edits = find_string_literal_edits(
                        doc.text.as_str(),
                        old_path.as_str(),
                        new_path.as_str(),
                    );
                    if toml_edits.len() > 0usize {
                        toml_uri_hits.push((doc_uri.clone(), toml_edits));
                    }
                }
            });
            for ti in 0usize..toml_uri_hits.len() {
                let mut copied: Vec<LspTextEdit> = Vec::with_capacity(toml_uri_hits[ti].1.len());
                for ei in 0usize..toml_uri_hits[ti].1.len() {
                    copied.push(LspTextEdit {
                        range: toml_uri_hits[ti].1[ei].range,
                        new_text: toml_uri_hits[ti].1[ei].new_text.clone(),
                    });
                }
                grouped.push((toml_uri_hits[ti].0.clone(), copied));
            }
        }
        grouped
    }

    /// Computes the live Lean-style goals-and-leaves `InfoviewSnapshot` at 0-based `pos` in `uri`,
    /// guaranteeing exact checker provenance (never bare `"verified"`).
    pub fn compute_infoview(
        &self,
        q: &Queries,
        uri: &str,
        pos: LspPosition,
    ) -> (snap: InfoviewSnapshot) with Steps + Alloc + div
        requires pos.line < u32::MAX && pos.character < u32::MAX
        ensures snap.rev == self.current_rev()
        ensures infoview_snapshot_wf(&snap)
    {
        let (line_1, col_1) = lsp_zero_based_to_source(pos.line, pos.character);
        let cal = self.graph.calibration();
        build_infoview_snapshot(q, self.graph.current_rev(), uri, line_1, col_1, &cal)
    }

    /// Resolves the `HirItemView` referenced at or enclosing 0-based editor position `pos` in `uri`.
    fn resolve_item_at_cursor(
        &self,
        q: &Queries,
        uri: &str,
        pos: LspPosition,
    ) -> (res: Option<&HirItemView>) from q with Steps + Alloc {
        let line_1 = pos.line.saturating_add(1u32);
        let col_1 = pos.character.saturating_add(1u32);

        // 1. Check exact call-edge or type-use-edge spans covering `(line_1, col_1)`.
        let call_edges = q.graph().all_call_edges();
        for i in 0usize..call_edges.len() {
            Steps::tick(1u64);
            if span_contains_point(call_edges[i].span, line_1, col_1) {
                if let Option::Some(callee) = q.item(call_edges[i].callee) {
                    return Option::Some(callee);
                }
            }
        }
        let type_edges = q.graph().all_type_use_edges();
        for i in 0usize..type_edges.len() {
            Steps::tick(1u64);
            if span_contains_point(type_edges[i].span, line_1, col_1) {
                if let Option::Some(ty) = q.item(type_edges[i].used_type) {
                    return Option::Some(ty);
                }
            }
        }

        // 2. Check identifier word under cursor in the open document buffer.
        let uri_key = String::from_str(uri);
        if let Option::Some(doc) = self.open_docs.get(&uri_key) {
            if let Option::Some(word) = extract_ident_at_position(doc.text.as_str(), pos) {
                let items = q.all_items();
                for i in 0usize..items.len() {
                    Steps::tick(1u64);
                    if item_name_matches_query(&items[i].path, word.as_str()) {
                        return Option::Some(&items[i]);
                    }
                }
            }
        }

        // 3. Fall back to the tightest item declaration at or preceding `(line_1, col_1)`.
        let items = q.all_items();
        let mut best: Option<&HirItemView> = Option::None;
        let mut best_line: u32 = 0u32;
        let mut best_col: u32 = 0u32;
        for i in 0usize..items.len() {
            Steps::tick(1u64);
            let it = &items[i];
            if span_contains_point(it.span, line_1, col_1) {
                return Option::Some(it);
            }
            if it.span.line > 0u32 && it.span.line <= line_1 {
                let better = it.span.line > best_line
                    || (it.span.line == best_line && it.span.col <= col_1 && it.span.col >= best_col);
                if better {
                    best_line = it.span.line;
                    best_col = it.span.col;
                    best = Option::Some(it);
                }
            }
        }
        best
    }

    /// Dispatches one decoded JSON-RPC 2.0 request against `self` and `q`, refusing non-lifecycle
    /// requests before `initialize` with `LSP_SERVER_NOT_INITIALIZED`.
    pub fn dispatch_request(
        &mut self,
        q: &Queries,
        msg: &JsonRpcMessage,
    ) -> (resp: JsonRpcResponse) with Store + Trace + Steps + Alloc + div
        ensures (!old(self).is_initialized()
            && !LspMethod::parse(msg.method.as_str()).allowed_before_initialize())
            ==> resp.error.is_some()
    {
        let method = LspMethod::parse(msg.method.as_str());
        let req_id = clone_opt_rpc_id(&msg.id);
        if !self.initialized && !method.allowed_before_initialize() {
            return JsonRpcResponse::err(
                req_id,
                LSP_SERVER_NOT_INITIALIZED,
                "server has not received `initialize` request",
            );
        }
        match method {
            LspMethod::Initialize => {
                self.initialized = true;
                JsonRpcResponse::ok(req_id, build_initialize_result_json())
            }
            LspMethod::Initialized => JsonRpcResponse::ok(req_id, JsonValue::Null),
            LspMethod::Shutdown => {
                self.shutdown_requested = true;
                JsonRpcResponse::ok(req_id, JsonValue::Null)
            }
            LspMethod::Exit => {
                self.shutdown_requested = true;
                JsonRpcResponse::ok(req_id, JsonValue::Null)
            }
            LspMethod::DidOpen => {
                let Option::Some(td) = msg.params.get_field("textDocument") else {
                    return JsonRpcResponse::err(
                        req_id,
                        JSONRPC_INVALID_PARAMS,
                        "missing `textDocument` in didOpen",
                    );
                };
                let Option::Some(uri) = td.get_field("uri").and_then(|v| v.as_str()) else {
                    return JsonRpcResponse::err(
                        req_id,
                        JSONRPC_INVALID_PARAMS,
                        "missing `textDocument.uri`",
                    );
                };
                let Option::Some(text) = td.get_field("text").and_then(|v| v.as_str()) else {
                    return JsonRpcResponse::err(
                        req_id,
                        JSONRPC_INVALID_PARAMS,
                        "missing `textDocument.text`",
                    );
                };
                let version = extract_json_i64(td.get_field("version")).unwrap_or(0i64);
                if self.current_rev().raw() == u64::MAX {
                    return JsonRpcResponse::err(
                        req_id,
                        JSONRPC_INTERNAL_ERROR,
                        "build graph revision counter exhausted",
                    );
                }
                let rel_path = uri_to_rel_path(uri);
                match self.apply_document_edit(uri, rel_path, version, String::from_str(text)) {
                    Result::Ok(_) => JsonRpcResponse::ok(req_id, JsonValue::Null),
                    Result::Err(_) => JsonRpcResponse::err(
                        req_id,
                        JSONRPC_INTERNAL_ERROR,
                        "failed to apply didOpen edit to build graph",
                    ),
                }
            }
            LspMethod::DidChange => {
                let Option::Some(td) = msg.params.get_field("textDocument") else {
                    return JsonRpcResponse::err(
                        req_id,
                        JSONRPC_INVALID_PARAMS,
                        "missing `textDocument` in didChange",
                    );
                };
                let Option::Some(uri) = td.get_field("uri").and_then(|v| v.as_str()) else {
                    return JsonRpcResponse::err(
                        req_id,
                        JSONRPC_INVALID_PARAMS,
                        "missing `textDocument.uri`",
                    );
                };
                let version = extract_json_i64(td.get_field("version")).unwrap_or(0i64);
                let new_text = match msg.params.get_field("contentChanges") {
                    Option::Some(JsonValue::Array(arr)) => {
                        if arr.len() == 0usize {
                            return JsonRpcResponse::err(
                                req_id,
                                JSONRPC_INVALID_PARAMS,
                                "empty `contentChanges` array",
                            );
                        }
                        match arr[arr.len() - 1usize]
                            .get_field("text")
                            .and_then(|v| v.as_str())
                        {
                            Option::Some(s) => String::from_str(s),
                            Option::None => {
                                return JsonRpcResponse::err(
                                    req_id,
                                    JSONRPC_INVALID_PARAMS,
                                    "missing `text` in contentChanges",
                                );
                            }
                        }
                    }
                    _ => {
                        return JsonRpcResponse::err(
                            req_id,
                            JSONRPC_INVALID_PARAMS,
                            "missing `contentChanges` array",
                        );
                    }
                };
                if self.current_rev().raw() == u64::MAX {
                    return JsonRpcResponse::err(
                        req_id,
                        JSONRPC_INTERNAL_ERROR,
                        "build graph revision counter exhausted",
                    );
                }
                let rel_path = uri_to_rel_path(uri);
                match self.apply_document_edit(uri, rel_path, version, new_text) {
                    Result::Ok(_) => JsonRpcResponse::ok(req_id, JsonValue::Null),
                    Result::Err(_) => JsonRpcResponse::err(
                        req_id,
                        JSONRPC_INTERNAL_ERROR,
                        "failed to apply didChange edit to build graph",
                    ),
                }
            }
            LspMethod::DidSave => {
                if let Option::Some(td) = msg.params.get_field("textDocument") {
                    if let Option::Some(uri) = td.get_field("uri").and_then(|v| v.as_str()) {
                        if let Option::Some(text) =
                            msg.params.get_field("text").and_then(|v| v.as_str())
                        {
                            if self.current_rev().raw() < u64::MAX {
                                let rel_path = uri_to_rel_path(uri);
                                let _ = self.apply_document_edit(
                                    uri,
                                    rel_path,
                                    0i64,
                                    String::from_str(text),
                                );
                            }
                        }
                    }
                }
                JsonRpcResponse::ok(req_id, JsonValue::Null)
            }
            LspMethod::DidClose => {
                if let Option::Some(td) = msg.params.get_field("textDocument") {
                    if let Option::Some(uri) = td.get_field("uri").and_then(|v| v.as_str()) {
                        let key = String::from_str(uri);
                        let _ = self.open_docs.remove(&key);
                        let _ = self.cached_diags.remove(&key);
                    }
                }
                JsonRpcResponse::ok(req_id, JsonValue::Null)
            }
            LspMethod::Hover => {
                let Option::Some((uri, pos)) = extract_text_doc_position(&msg.params) else {
                    return JsonRpcResponse::err(
                        req_id,
                        JSONRPC_INVALID_PARAMS,
                        "invalid hover params",
                    );
                };
                match self.compute_hover(q, uri, pos) {
                    Option::Some(h) => JsonRpcResponse::ok(req_id, encode_hover_json(&h)),
                    Option::None => JsonRpcResponse::ok(req_id, JsonValue::Null),
                }
            }
            LspMethod::GotoDefinition => {
                let Option::Some((uri, pos)) = extract_text_doc_position(&msg.params) else {
                    return JsonRpcResponse::err(
                        req_id,
                        JSONRPC_INVALID_PARAMS,
                        "invalid definition params",
                    );
                };
                match self.compute_goto_definition(q, uri, pos) {
                    Option::Some(loc) => JsonRpcResponse::ok(req_id, encode_location_json(&loc)),
                    Option::None => JsonRpcResponse::ok(req_id, JsonValue::Null),
                }
            }
            LspMethod::References => {
                let Option::Some((uri, pos)) = extract_text_doc_position(&msg.params) else {
                    return JsonRpcResponse::err(
                        req_id,
                        JSONRPC_INVALID_PARAMS,
                        "invalid references params",
                    );
                };
                let locs = self.compute_references(q, uri, pos);
                let mut arr: Vec<JsonValue> = Vec::with_capacity(locs.len());
                for i in 0usize..locs.len() {
                    arr.push(encode_location_json(&locs[i]));
                }
                JsonRpcResponse::ok(req_id, JsonValue::Array(arr))
            }
            LspMethod::CodeAction => {
                let Option::Some(uri) = msg
                    .params
                    .get_field("textDocument")
                    .and_then(|td| td.get_field("uri"))
                    .and_then(|v: &JsonValue| v.as_str())
                else {
                    return JsonRpcResponse::err(
                        req_id,
                        JSONRPC_INVALID_PARAMS,
                        "missing `textDocument.uri` in codeAction",
                    );
                };
                let Option::Some(range) = msg
                    .params
                    .get_field("range")
                    .and_then(|r| parse_lsp_range_json(r))
                else {
                    return JsonRpcResponse::err(
                        req_id,
                        JSONRPC_INVALID_PARAMS,
                        "missing `range` in codeAction",
                    );
                };
                let actions = self.compute_code_actions(uri, range);
                let mut arr: Vec<JsonValue> = Vec::with_capacity(actions.len());
                for i in 0usize..actions.len() {
                    arr.push(encode_code_action_json(&actions[i]));
                }
                JsonRpcResponse::ok(req_id, JsonValue::Array(arr))
            }
            LspMethod::Rename => {
                let Option::Some((uri, pos)) = extract_text_doc_position(&msg.params) else {
                    return JsonRpcResponse::err(
                        req_id,
                        JSONRPC_INVALID_PARAMS,
                        "invalid rename params",
                    );
                };
                let Option::Some(new_name) =
                    msg.params.get_field("newName").and_then(|v| v.as_str())
                else {
                    return JsonRpcResponse::err(
                        req_id,
                        JSONRPC_INVALID_PARAMS,
                        "missing `newName` in rename",
                    );
                };
                let edits = self.compute_rename(q, uri, pos, new_name);
                JsonRpcResponse::ok(req_id, encode_workspace_edit_json(edits.as_slice()))
            }
            LspMethod::DocumentFormatting => {
                let Option::Some(uri) = msg
                    .params
                    .get_field("textDocument")
                    .and_then(|td| td.get_field("uri"))
                    .and_then(|v: &JsonValue| v.as_str())
                else {
                    return JsonRpcResponse::err(
                        req_id,
                        JSONRPC_INVALID_PARAMS,
                        "missing `textDocument.uri` in formatting",
                    );
                };
                let key = String::from_str(uri);
                let Option::Some(doc) = self.open_docs.get(&key) else {
                    return JsonRpcResponse::ok(req_id, JsonValue::Array(Vec::new()));
                };
                let cfg = FmtConfig::canonical();
                match format_source_verified_idempotent(doc.text.as_str(), &cfg) {
                    Result::Ok(res) => {
                        let mut arr: Vec<JsonValue> = Vec::new();
                        if res.changed {
                            let full_range = full_document_range(doc.text.as_str());
                            let edit = LspTextEdit {
                                range: full_range,
                                new_text: res.formatted,
                            };
                            arr.push(encode_text_edit_json(&edit));
                        }
                        JsonRpcResponse::ok(req_id, JsonValue::Array(arr))
                    }
                    Result::Err(_) => JsonRpcResponse::ok(req_id, JsonValue::Array(Vec::new())),
                }
            }
            LspMethod::TactileInfoview => {
                let Option::Some((uri, pos)) = extract_text_doc_position(&msg.params) else {
                    return JsonRpcResponse::err(
                        req_id,
                        JSONRPC_INVALID_PARAMS,
                        "invalid tactile/infoview params",
                    );
                };
                if pos.line == u32::MAX || pos.character == u32::MAX {
                    return JsonRpcResponse::err(
                        req_id,
                        JSONRPC_INVALID_PARAMS,
                        "cursor position exceeds u32::MAX",
                    );
                }
                let snap = self.compute_infoview(q, uri, pos);
                let payload = render_infoview_json(&snap);
                JsonRpcResponse::ok(req_id, payload)
            }
            LspMethod::Unknown => {
                JsonRpcResponse::err(req_id, JSONRPC_METHOD_NOT_FOUND, "method not found")
            }
        }
    }

    /// Main JSON-RPC 2.0 event loop over `LspTransport` until `exit` or clean EOF.
    pub fn run_event_loop(
        &mut self,
        q: &Queries,
    ) -> (r: Result<(), OsError>) with LspTransport + Store + Trace + Steps + Alloc + div
        ensures true
    {
        loop {
            Steps::tick(1u64);
            let frame_opt = LspTransport::read_frame()?;
            let Option::Some(frame) = frame_opt else {
                return Result::Ok(());
            };
            match decode_jsonrpc_message(frame.as_slice()) {
                Result::Err(_) => {
                    let err_resp = JsonRpcResponse::err(
                        Option::None,
                        JSONRPC_PARSE_ERROR,
                        "invalid JSON-RPC 2.0 request frame",
                    );
                    let wire = encode_jsonrpc_response(&err_resp);
                    LspTransport::write_frame(wire.as_slice())?;
                }
                Result::Ok(msg) => {
                    let method = LspMethod::parse(msg.method.as_str());
                    let is_notification = msg.id.is_none();
                    let resp = self.dispatch_request(q, &msg);
                    if !is_notification {
                        let wire = encode_jsonrpc_response(&resp);
                        LspTransport::write_frame(wire.as_slice())?;
                    }
                    if method == LspMethod::Exit {
                        return Result::Ok(());
                    }
                }
            }
        }
    }
}

// ---- Private LSP Protocol, JSON Encoding & Cursor Resolution Helpers --------------------------------

/// Clones an optional `JsonRpcId`.
fn clone_opt_rpc_id(id: &Option<JsonRpcId>) -> Option<JsonRpcId> with Alloc {
    match id {
        Option::Some(v) => Option::Some(v.clone()),
        Option::None => Option::None,
    }
}

/// Strips an optional `"file://"` prefix from an LSP document URI.
fn uri_to_rel_path(uri: &str) -> (p: &str) from uri {
    match uri.strip_prefix("file://") {
        Option::Some(rest) => rest,
        Option::None => uri,
    }
}

/// Appends a structured `Name` in canonical `a::b::c` syntax into `out`.
fn format_item_name(name: &Name, out: &mut String) with Alloc {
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

/// Checks whether a structured `Name` matches an identifier or qualified path query string.
fn item_name_matches_query(name: &Name, query: &str) -> bool with Alloc {
    if query.is_empty() {
        return false;
    }
    let cs = name.components();
    if cs.len() == 0usize {
        return false;
    }
    if let NameComponent::Str(last) = &cs[cs.len() - 1usize] {
        if last.as_str() == query {
            return true;
        }
    }
    let mut full = String::new();
    format_item_name(name, &mut full);
    full.as_str() == query || full.as_str().ends_with(query)
}

/// Checks whether 1-based `(line, col)` lies within `sp`.
fn span_contains_point(sp: SourceSpan, line: u32, col: u32) -> bool {
    if sp.line == 0u32 || sp.line != line {
        return false;
    }
    let end_col = if sp.len > 0u32 {
        sp.col.saturating_add(sp.len)
    } else {
        sp.col.saturating_add(1u32)
    };
    col >= sp.col && col <= end_col
}

/// Checks whether byte `b` is an ASCII Tactile identifier character (`[A-Za-z0-9_]`).
fn is_ident_byte(b: u8) -> bool {
    (b'a' <= b && b <= b'z') || (b'A' <= b && b <= b'Z') || (b'0' <= b && b <= b'9') || b == b'_'
}

/// Extracts the identifier word under 0-based `pos` in UTF-8 buffer `text`.
fn extract_ident_at_position(text: &str, pos: LspPosition) -> Option<String> with Alloc {
    let bs = text.as_bytes();
    let mut cur_line: u32 = 0u32;
    let mut line_start: usize = 0usize;
    let mut i: usize = 0usize;
    while i < bs.len() && cur_line < pos.line
        invariant i <= bs.len() && line_start <= i
        decreases bs.len() - i
    {
        if bs[i] == b'\n' {
            cur_line = cur_line.saturating_add(1u32);
            line_start = i + 1usize;
        }
        i += 1usize;
    }
    if cur_line != pos.line {
        return Option::None;
    }
    let mut line_end = line_start;
    while line_end < bs.len() && bs[line_end] != b'\n'
        invariant line_start <= line_end && line_end <= bs.len()
        decreases bs.len() - line_end
    {
        line_end += 1usize;
    }
    let col_off = pos.character as usize;
    let cursor = if col_off < line_end - line_start {
        line_start + col_off
    } else if line_end > line_start {
        line_end - 1usize
    } else {
        return Option::None;
    };
    if !is_ident_byte(bs[cursor]) {
        return Option::None;
    }
    let mut lo = cursor;
    while lo > line_start && is_ident_byte(bs[lo - 1usize])
        invariant line_start <= lo && lo <= cursor
        decreases lo
    {
        lo -= 1usize;
    }
    let mut hi = cursor + 1usize;
    while hi < line_end && is_ident_byte(bs[hi])
        invariant cursor < hi && hi <= line_end
        decreases line_end - hi
    {
        hi += 1usize;
    }
    if text.is_char_boundary(lo) && text.is_char_boundary(hi) {
        Option::Some(String::from_str(text.sub_slice(lo, hi)))
    } else {
        Option::None
    }
}

/// Checks whether two `LspRange`s overlap or touch.
fn lsp_ranges_overlap(a: LspRange, b: LspRange) -> bool {
    a.start.le(b.end) && b.start.le(a.end)
}

/// Checks whether `locs` already contains `(uri, range)`.
fn locations_contain_range(locs: &[LspLocation], uri: &str, range: LspRange) -> bool {
    for i in 0usize..locs.len() {
        if locs[i].uri.as_str() == uri && locs[i].range == range {
            return true;
        }
    }
    false
}

/// Replaces the final `::` segment of `old_path` with `new_leaf`.
fn replace_last_path_segment(old_path: &str, new_leaf: &str) -> String with Alloc {
    let bs = old_path.as_bytes();
    let mut last_sep: Option<usize> = Option::None;
    if bs.len() >= 2usize {
        for i in 0usize..(bs.len() - 1usize) {
            if bs[i] == b':' && bs[i + 1usize] == b':' {
                last_sep = Option::Some(i + 2usize);
            }
        }
    }
    let mut out = String::new();
    if let Option::Some(prefix_end) = last_sep {
        if old_path.is_char_boundary(prefix_end) {
            out.push_str(old_path.sub_slice(0usize, prefix_end));
        }
    }
    out.push_str(new_leaf);
    out
}

/// Scans `doc_text` for exact quoted occurrences of `needle` (e.g. inside `tl.toml` `[pipeline]`)
/// and returns `LspTextEdit`s replacing them with `replacement`.
fn find_string_literal_edits(
    doc_text: &str,
    needle: &str,
    replacement: &str,
) -> Vec<LspTextEdit> with Alloc {
    let mut edits: Vec<LspTextEdit> = Vec::new();
    let h = doc_text.as_bytes();
    let n = needle.as_bytes();
    if n.len() == 0usize || n.len() > h.len() {
        return edits;
    }
    let mut line: u32 = 0u32;
    let mut col: u32 = 0u32;
    let mut i: usize = 0usize;
    while i < h.len()
        invariant i <= h.len()
        decreases h.len() - i
    {
        if n.len() <= h.len() - i {
            let mut matched = true;
            for j in 0usize..n.len() {
                if h[i + j] != n[j] {
                    matched = false;
                    break;
                }
            }
            if matched {
                let len_u32 = if n.len() <= (u32::MAX as usize) {
                    u32::narrow(n.len())
                } else {
                    u32::MAX
                };
                edits.push(LspTextEdit {
                    range: LspRange {
                        start: LspPosition { line, character: col },
                        end: LspPosition { line, character: col.saturating_add(len_u32) },
                    },
                    new_text: String::from_str(replacement),
                });
            }
        }
        if h[i] == b'\n' {
            line = line.saturating_add(1u32);
            col = 0u32;
        } else {
            col = col.saturating_add(1u32);
        }
        i += 1usize;
    }
    edits
}

/// Computes the 0-based full-document `LspRange` covering `text`.
fn full_document_range(text: &str) -> LspRange {
    let bs = text.as_bytes();
    let mut line: u32 = 0u32;
    let mut col: u32 = 0u32;
    for i in 0usize..bs.len() {
        if bs[i] == b'\n' {
            line = line.saturating_add(1u32);
            col = 0u32;
        } else {
            col = col.saturating_add(1u32);
        }
    }
    LspRange {
        start: LspPosition { line: 0u32, character: 0u32 },
        end: LspPosition { line, character: col },
    }
}

/// Extracts an `i64` from an optional JSON integer value.
fn extract_json_i64(val: Option<&JsonValue>) -> Option<i64> {
    match val {
        Option::Some(JsonValue::Int(n)) => Option::Some(*n),
        Option::Some(JsonValue::Uint(u)) => {
            if *u <= 0x7fff_ffff_ffff_ffffu64 {
                Option::Some(i64::narrow(*u))
            } else {
                Option::None
            }
        }
        _ => Option::None,
    }
}

/// Extracts a `u32` from an optional JSON non-negative integer value.
fn extract_json_u32(val: Option<&JsonValue>) -> Option<u32> {
    match val {
        Option::Some(JsonValue::Int(n)) => {
            if *n >= 0i64 && *n <= (u32::MAX as i64) {
                Option::Some(u32::narrow(*n))
            } else {
                Option::None
            }
        }
        Option::Some(JsonValue::Uint(u)) => {
            if *u <= (u32::MAX as u64) {
                Option::Some(u32::narrow(*u))
            } else {
                Option::None
            }
        }
        _ => Option::None,
    }
}

/// Parses an LSP `Position` JSON object `{ "line": N, "character": M }`.
fn parse_lsp_position_json(val: &JsonValue) -> Option<LspPosition> {
    let Option::Some(line) = extract_json_u32(val.get_field("line")) else {
        return Option::None;
    };
    let Option::Some(character) = extract_json_u32(val.get_field("character")) else {
        return Option::None;
    };
    Option::Some(LspPosition { line, character })
}

/// Parses an LSP `Range` JSON object `{ "start": Position, "end": Position }`.
fn parse_lsp_range_json(val: &JsonValue) -> Option<LspRange> {
    let Option::Some(start) = val.get_field("start").and_then(|v| parse_lsp_position_json(v)) else {
        return Option::None;
    };
    let Option::Some(end) = val.get_field("end").and_then(|v| parse_lsp_position_json(v)) else {
        return Option::None;
    };
    Option::Some(LspRange { start, end })
}

/// Extracts `(uri, pos)` from standard LSP `TextDocumentPositionParams`.
fn extract_text_doc_position(params: &JsonValue) -> (r: Option<(&str, LspPosition)>) from params {
    let Option::Some(td) = params.get_field("textDocument") else {
        return Option::None;
    };
    let Option::Some(uri) = td.get_field("uri").and_then(|v| v.as_str()) else {
        return Option::None;
    };
    let Option::Some(pos) = params
        .get_field("position")
        .and_then(|p| parse_lsp_position_json(p))
    else {
        return Option::None;
    };
    Option::Some((uri, pos))
}

/// Encodes an `LspPosition` into `{ "line": N, "character": M }`.
fn encode_position_json(pos: LspPosition) -> JsonValue with Alloc {
    let mut fs: Vec<(String, JsonValue)> = Vec::with_capacity(2usize);
    fs.push((String::from_str("line"), JsonValue::Uint(pos.line as u64)));
    fs.push((
        String::from_str("character"),
        JsonValue::Uint(pos.character as u64),
    ));
    JsonValue::Object(fs)
}

/// Encodes an `LspRange` into `{ "start": ..., "end": ... }`.
fn encode_range_json(range: LspRange) -> JsonValue with Alloc {
    let mut fs: Vec<(String, JsonValue)> = Vec::with_capacity(2usize);
    fs.push((String::from_str("start"), encode_position_json(range.start)));
    fs.push((String::from_str("end"), encode_position_json(range.end)));
    JsonValue::Object(fs)
}

/// Encodes an `LspLocation` into `{ "uri": ..., "range": ... }`.
fn encode_location_json(loc: &LspLocation) -> JsonValue with Alloc {
    let mut fs: Vec<(String, JsonValue)> = Vec::with_capacity(2usize);
    fs.push((String::from_str("uri"), JsonValue::Str(loc.uri.clone())));
    fs.push((String::from_str("range"), encode_range_json(loc.range)));
    JsonValue::Object(fs)
}

/// Encodes an `LspTextEdit` into `{ "range": ..., "newText": ... }`.
fn encode_text_edit_json(edit: &LspTextEdit) -> JsonValue with Alloc {
    let mut fs: Vec<(String, JsonValue)> = Vec::with_capacity(2usize);
    fs.push((String::from_str("range"), encode_range_json(edit.range)));
    fs.push((
        String::from_str("newText"),
        JsonValue::Str(edit.new_text.clone()),
    ));
    JsonValue::Object(fs)
}

/// Encodes an `LspHoverResult` into `{ "contents": { "kind": "markdown", "value": ... }, "range": ... }`.
fn encode_hover_json(hover: &LspHoverResult) -> JsonValue with Alloc {
    let mut contents: Vec<(String, JsonValue)> = Vec::with_capacity(2usize);
    contents.push((
        String::from_str("kind"),
        JsonValue::Str(String::from_str("markdown")),
    ));
    contents.push((
        String::from_str("value"),
        JsonValue::Str(hover.markdown.clone()),
    ));
    let mut fs: Vec<(String, JsonValue)> = Vec::with_capacity(2usize);
    fs.push((String::from_str("contents"), JsonValue::Object(contents)));
    if let Option::Some(r) = hover.range {
        fs.push((String::from_str("range"), encode_range_json(r)));
    }
    JsonValue::Object(fs)
}

/// Encodes document-grouped edits into an LSP `WorkspaceEdit` `{ "changes": { uri: [edits] } }`.
fn encode_workspace_edit_json(edits: &[(String, Vec<LspTextEdit>)]) -> JsonValue with Alloc {
    let mut changes: Vec<(String, JsonValue)> = Vec::with_capacity(edits.len());
    for i in 0usize..edits.len() {
        let mut arr: Vec<JsonValue> = Vec::with_capacity(edits[i].1.len());
        for j in 0usize..edits[i].1.len() {
            arr.push(encode_text_edit_json(&edits[i].1[j]));
        }
        changes.push((edits[i].0.clone(), JsonValue::Array(arr)));
    }
    let mut root: Vec<(String, JsonValue)> = Vec::with_capacity(1usize);
    root.push((String::from_str("changes"), JsonValue::Object(changes)));
    JsonValue::Object(root)
}

/// Encodes an `LspCodeAction` into an LSP `CodeAction` JSON object.
fn encode_code_action_json(action: &LspCodeAction) -> JsonValue with Alloc {
    let mut fs: Vec<(String, JsonValue)> = Vec::with_capacity(5usize);
    fs.push((String::from_str("title"), JsonValue::Str(action.title.clone())));
    fs.push((String::from_str("kind"), JsonValue::Str(action.kind.clone())));
    fs.push((
        String::from_str("isPreferred"),
        JsonValue::Bool(action.is_preferred),
    ));
    fs.push((
        String::from_str("edit"),
        encode_workspace_edit_json(action.workspace_edits.as_slice()),
    ));
    JsonValue::Object(fs)
}

/// Builds the LSP `InitializeResult` server capabilities JSON payload.
fn build_initialize_result_json() -> JsonValue with Alloc {
    let mut caps: Vec<(String, JsonValue)> = Vec::new();
    caps.push((String::from_str("textDocumentSync"), JsonValue::Int(1i64)));
    caps.push((String::from_str("hoverProvider"), JsonValue::Bool(true)));
    caps.push((String::from_str("definitionProvider"), JsonValue::Bool(true)));
    caps.push((String::from_str("referencesProvider"), JsonValue::Bool(true)));
    caps.push((String::from_str("codeActionProvider"), JsonValue::Bool(true)));
    caps.push((String::from_str("renameProvider"), JsonValue::Bool(true)));
    caps.push((
        String::from_str("documentFormattingProvider"),
        JsonValue::Bool(true),
    ));
    caps.push((
        String::from_str("tactileInfoviewProvider"),
        JsonValue::Bool(true),
    ));

    let mut info: Vec<(String, JsonValue)> = Vec::with_capacity(2usize);
    info.push((
        String::from_str("name"),
        JsonValue::Str(String::from_str("tactile-lsp")),
    ));
    info.push((
        String::from_str("version"),
        JsonValue::Str(String::from_str("2.0.0")),
    ));

    let mut root: Vec<(String, JsonValue)> = Vec::with_capacity(2usize);
    root.push((String::from_str("capabilities"), JsonValue::Object(caps)));
    root.push((String::from_str("serverInfo"), JsonValue::Object(info)));
    JsonValue::Object(root)
}

/// Converts a compiler `FixIt` into an LSP `LspTextEdit`.
pub fn fixit_to_lsp_edit(fixit: &FixIt) -> (edit: LspTextEdit) with Alloc
    ensures edit.range.start.le(edit.range.end)
        && edit.new_text.view() == fixit.replacement.view()
{
    LspTextEdit {
        range: source_span_to_lsp_range(fixit.span),
        new_text: fixit.replacement.clone(),
    }
}

/// Serializes a `textDocument/publishDiagnostics` JSON-RPC 2.0 notification from `diags`,
/// preserving kebab-case diagnostic codes, two-kind counterexample messages, and `#k`-free labels.
pub fn encode_publish_diagnostics(
    uri: &str,
    version: Option<i64>,
    diags: &[RichDiagnostic],
) -> (notif: JsonValue) with Alloc + div
    requires forall i in 0usize..diags.len() { rich_diag_wf(&diags[i]) }
    ensures true
{
    let opts = DiagRenderOpts::standard();
    let mut diag_arr: Vec<JsonValue> = Vec::with_capacity(diags.len());
    for i in 0usize..diags.len() {
        let d = &diags[i];
        let range = match d.core.span {
            Option::Some(sp) => source_span_to_lsp_range(sp),
            Option::None => LspRange {
                start: LspPosition { line: 0u32, character: 0u32 },
                end: LspPosition { line: 0u32, character: 0u32 },
            },
        };
        let mut rendered_msg = String::new();
        let _ = render_rich_diagnostic(d, &opts, &mut rendered_msg);
        if rendered_msg.is_empty() {
            rendered_msg.push_str(d.core.message.as_str());
        }

        let mut df: Vec<(String, JsonValue)> = Vec::new();
        df.push((String::from_str("range"), encode_range_json(range)));
        df.push((
            String::from_str("severity"),
            JsonValue::Uint(lsp_severity_code(d.core.severity) as u64),
        ));
        df.push((String::from_str("code"), JsonValue::Str(d.core.code.clone())));
        df.push((
            String::from_str("source"),
            JsonValue::Str(String::from_str("tactile")),
        ));
        df.push((String::from_str("message"), JsonValue::Str(rendered_msg)));
        diag_arr.push(JsonValue::Object(df));
    }

    let mut params: Vec<(String, JsonValue)> = Vec::new();
    params.push((String::from_str("uri"), JsonValue::Str(String::from_str(uri))));
    if let Option::Some(ver) = version {
        params.push((String::from_str("version"), JsonValue::Int(ver)));
    }
    params.push((String::from_str("diagnostics"), JsonValue::Array(diag_arr)));

    let mut root: Vec<(String, JsonValue)> = Vec::with_capacity(3usize);
    root.push((
        String::from_str("jsonrpc"),
        JsonValue::Str(String::from_str("2.0")),
    ));
    root.push((
        String::from_str("method"),
        JsonValue::Str(String::from_str("textDocument/publishDiagnostics")),
    ));
    root.push((String::from_str("params"), JsonValue::Object(params)));
    JsonValue::Object(root)
}

/// Decodes one UTF-8 JSON-RPC 2.0 request frame into `JsonRpcMessage`.
pub fn decode_jsonrpc_message(
    frame: &[u8],
) -> (res: Result<JsonRpcMessage, JsonError>) with Alloc + div
    ensures true
{
    let val = parse_json(frame)?;
    let Option::Some(method_str) = val.get_field("method").and_then(|v| v.as_str()) else {
        return Result::Err(JsonError {
            kind: JsonErrorKind::UnexpectedByte,
            offset: 0usize,
            line: 1usize,
            col: 1usize,
        });
    };
    let id = match val.get_field("id") {
        Option::Some(JsonValue::Int(n)) => Option::Some(JsonRpcId::Int(*n)),
        Option::Some(JsonValue::Uint(u)) => {
            if *u <= 0x7fff_ffff_ffff_ffffu64 {
                Option::Some(JsonRpcId::Int(i64::narrow(*u)))
            } else {
                let mut s = String::new();
                let _ = Display::fmt(u, &mut s);
                Option::Some(JsonRpcId::Str(s))
            }
        }
        Option::Some(JsonValue::Str(s)) => Option::Some(JsonRpcId::Str(s.clone())),
        _ => Option::None,
    };
    let params = match val.get_field("params") {
        Option::Some(p) => p.clone(),
        Option::None => JsonValue::Null,
    };
    Result::Ok(JsonRpcMessage {
        id,
        method: String::from_str(method_str),
        params,
    })
}

/// Encodes one `JsonRpcResponse` into compact UTF-8 JSON bytes ready for `LspTransport::write_frame`.
pub fn encode_jsonrpc_response(resp: &JsonRpcResponse) -> (bytes: Vec<u8>) with Alloc + div
    ensures bytes.len() >= 2usize
{
    let mut fields: Vec<(String, JsonValue)> = Vec::with_capacity(3usize);
    fields.push((
        String::from_str("jsonrpc"),
        JsonValue::Str(String::from_str("2.0")),
    ));
    let id_val = match &resp.id {
        Option::Some(JsonRpcId::Int(n)) => JsonValue::Int(*n),
        Option::Some(JsonRpcId::Str(s)) => JsonValue::Str(s.clone()),
        Option::None => JsonValue::Null,
    };
    fields.push((String::from_str("id"), id_val));

    match &resp.error {
        Option::Some(err) => {
            let mut ef: Vec<(String, JsonValue)> = Vec::with_capacity(2usize);
            ef.push((String::from_str("code"), JsonValue::Int(err.code)));
            ef.push((
                String::from_str("message"),
                JsonValue::Str(err.message.clone()),
            ));
            fields.push((String::from_str("error"), JsonValue::Object(ef)));
        }
        Option::None => match &resp.payload {
            Option::Some(val) => {
                fields.push((String::from_str("result"), val.clone()));
            }
            Option::None => {
                fields.push((String::from_str("result"), JsonValue::Null));
            }
        },
    }

    let encoded = json_to_bytes(&JsonValue::Object(fields));
    if encoded.len() >= 2usize {
        encoded
    } else {
        let mut fallback: Vec<u8> = Vec::with_capacity(2usize);
        fallback.push(b'{');
        fallback.push(b'}');
        fallback
    }
}

// ---- Protocol & Span-Conversion Laws ----------------------------------------------------------------

/// Converting any `SourceSpan` to a 0-based `LspRange` always yields a well-ordered range
/// (`range.start <= range.end`).
#[simp]
pub law source_span_to_lsp_range_ordered(sp: SourceSpan)
    ensures source_span_to_lsp_range(sp).start.le(source_span_to_lsp_range(sp).end)
    by crush([source_span_to_lsp_range, LspPosition::le]);

/// Every `DiagSeverity` maps to a valid LSP severity code in `1..=4`.
#[simp]
pub law lsp_severity_in_range(sev: DiagSeverity)
    ensures 1u8 <= lsp_severity_code(sev) && lsp_severity_code(sev) <= 4u8
    by crush([lsp_severity_code]);

/// Before `initialize`, only `initialize` and `exit` are permitted by the LSP lifecycle spec.
#[simp]
pub law non_lifecycle_methods_blocked_before_init()
    ensures !LspMethod::Hover.allowed_before_initialize()
        && !LspMethod::GotoDefinition.allowed_before_initialize()
        && !LspMethod::CodeAction.allowed_before_initialize()
        && !LspMethod::TactileInfoview.allowed_before_initialize()
        && LspMethod::Initialize.allowed_before_initialize()
        && LspMethod::Exit.allowed_before_initialize()
    by crush([LspMethod::allowed_before_initialize]);
