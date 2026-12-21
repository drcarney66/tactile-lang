//! workspace loader, `tl.toml` manifest parser, module discovery,
//! O(1) cross-crate export index, and cross-reference validator (`compiler/driver/workspace.tl`).
//!
//! Zero hardcoded crate, workspace, or item names:
//! - Parses any `tl.toml` manifest (`[package]`, `[dependencies]`, `[proof]`, `[inst]`,
//!   `[pipeline]`, `[ratchets]`) including `#` comments, multi-line arrays, inline tables,
//!   escaped strings, and integers.
//! - Recursively resolves `[dependencies]` in deterministic topological order, deduplicating by
//!   normalized directory path and inspecting nested dependency manifests when present.
//! - Discovers `.tl` modules via POSIX `std::os::fs::read_dir_entries`, rejecting forbidden
//!   `mod.tl` files, placing explicit `entry` at `files[0]` and its declared
//!   `mod foo;` children in `files[1..]` in declaration order for `Resolver::resolve_crate`.
//! - Indexes every crate's declarations and `pub use` re-exports in an O(1) `HashMap`-backed
//!   `ExternCrateIndex` and validates `[proof]`, `[pipeline]`, and `use` cross-references.

use compiler::front::lex::{FileId, LexErr, LexOutput, Span, lex};
use compiler::front::parse::{
    AstArena, AstFile, AttrArgAst, AttrAst, DeclIdent, ExprKind, Item, ItemKind, OpenAst, ParseErr,
    Parser, PathSegKind, UsePath, UseTree, UseTreeKind, VisAst,
};
use compiler::front::resolve::{CrateId, DefId};
use door::types::{DiagSeverity, Diagnostic};
use ir::pass::Diag;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use lang::world::World;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::effect::Fail;
use std::os::fs::{r#exists as fs_exists, read_dir_entries, read_to_string};
use std::os::time::monotonic_ns;
use std::tools::blake3::hash as blake3_hash;

// ---- Path Utilities ---------------------------------------------------------------------------------

/// Returns `true` iff `path` ends with `".toml"`.
pub fn is_manifest_path(path: &str) -> bool {
    let bs = path.as_bytes();
    if bs.len() < 5usize {
        return false;
    }
    let n = bs.len();
    bs[n - 5usize] == b'.'
        && bs[n - 4usize] == b't'
        && bs[n - 3usize] == b'o'
        && bs[n - 2usize] == b'm'
        && bs[n - 1usize] == b'l'
}

/// Returns `true` iff `name` ends with `".tl"`.
fn has_tl_ext(name: &str) -> bool {
    let bs = name.as_bytes();
    if bs.len() <= 3usize {
        return false;
    }
    let n = bs.len();
    bs[n - 3usize] == b'.' && bs[n - 2usize] == b't' && bs[n - 1usize] == b'l'
}

/// Copies byte slice `bs[lo..hi]` into a validated `String` (assumes valid UTF-8 source slice).
fn slice_to_string(bs: &[u8], lo: usize, hi: usize) -> String with Alloc {
    if lo >= hi || hi > bs.len() {
        return String::new();
    }
    let mut buf: Vec<u8> = Vec::with_capacity(hi - lo);
    buf.extend_from_slice(bs.sub_slice(lo, hi));
    match String::from_utf8(buf) {
        Result::Ok(s) => s,
        Result::Err(_) => String::new(),
    }
}

/// Returns the parent directory component of `path`, or `"."` when no `/` is present.
pub fn path_dirname(path: &str) -> String with Alloc {
    let bs = path.as_bytes();
    let mut end = bs.len();
    while end > 1usize && bs[end - 1usize] == b'/'
        decreases end
    {
        end -= 1usize;
    }
    if end == 0usize {
        return String::from_str(".");
    }
    if end == 1usize && bs[0usize] == b'/' {
        return String::from_str("/");
    }
    let mut i = end;
    while i > 0usize
        decreases i
    {
        i -= 1usize;
        if bs[i] == b'/' {
            if i == 0usize {
                return String::from_str("/");
            }
            return slice_to_string(bs, 0usize, i);
        }
    }
    String::from_str(".")
}

/// Returns the trailing path component of `path` after the final `/`.
pub fn path_basename(path: &str) -> String with Alloc {
    let bs = path.as_bytes();
    let mut end = bs.len();
    while end > 1usize && bs[end - 1usize] == b'/'
        decreases end
    {
        end -= 1usize;
    }
    if end == 0usize {
        return String::new();
    }
    if end == 1usize && bs[0usize] == b'/' {
        return String::from_str("/");
    }
    let mut i = end;
    while i > 0usize
        decreases i
    {
        i -= 1usize;
        if bs[i] == b'/' {
            return slice_to_string(bs, i + 1usize, end);
        }
    }
    slice_to_string(bs, 0usize, end)
}

/// Joins `base` and `rel` with `/` unless `rel` is absolute or `base` is empty/`"."`.
pub fn path_join(base: &str, rel: &str) -> String with Alloc {
    let rb = rel.as_bytes();
    if rb.len() > 0usize && rb[0usize] == b'/' {
        return String::from_str(rel);
    }
    let bb = base.as_bytes();
    if bb.len() == 0usize || base == "." {
        return String::from_str(rel);
    }
    if rb.len() == 0usize {
        return String::from_str(base);
    }
    let has_slash = bb[bb.len() - 1usize] == b'/';
    let mut out = String::with_capacity(bb.len() + rb.len() + 1usize);
    out.push_str(base);
    if !has_slash {
        out.push('/');
    }
    out.push_str(rel);
    out
}

/// Normalizes a POSIX path by collapsing duplicate `/`, dropping `.`, and resolving `..`.
pub fn path_normalize(path: &str) -> String with Alloc {
    let bs = path.as_bytes();
    if bs.len() == 0usize {
        return String::from_str(".");
    }
    let is_abs = bs[0usize] == b'/';
    let mut segs: Vec<(usize, usize)> = Vec::new();
    let mut i: usize = 0usize;
    while i < bs.len()
        decreases bs.len() - i
    {
        while i < bs.len() && bs[i] == b'/'
            decreases bs.len() - i
        {
            i += 1usize;
        }
        let start = i;
        while i < bs.len() && bs[i] != b'/'
            decreases bs.len() - i
        {
            i += 1usize;
        }
        let end = i;
        if end == start {
            continue;
        }
        let seg_len = end - start;
        if seg_len == 1usize && bs[start] == b'.' {
            continue;
        }
        if seg_len == 2usize && bs[start] == b'.' && bs[start + 1usize] == b'.' {
            let can_pop = if segs.len() > 0usize {
                let last = segs[segs.len() - 1usize];
                !((last.1 - last.0) == 2usize && bs[last.0] == b'.' && bs[last.0 + 1usize] == b'.')
            } else {
                false
            };
            if can_pop {
                let _ = segs.pop();
            } else if !is_abs {
                segs.push((start, end));
            }
        } else {
            segs.push((start, end));
        }
    }
    if segs.len() == 0usize {
        if is_abs {
            return String::from_str("/");
        } else {
            return String::from_str(".");
        }
    }
    let mut out = String::with_capacity(bs.len() + 1usize);
    if is_abs {
        out.push('/');
    }
    for k in 0usize..segs.len() {
        if k > 0usize {
            out.push('/');
        }
        let s = slice_to_string(bs, segs[k].0, segs[k].1);
        out.push_str(s.as_str());
    }
    out
}

/// Appends decimal representation of `v` onto `out`.
fn push_usize_dec(out: &mut String, mut v: usize) with Alloc {
    if v == 0usize {
        out.push('0');
        return;
    }
    let mut digits: [u8; 24] = [0u8; 24];
    let mut n: usize = 0usize;
    while v > 0usize
        decreases v
    {
        digits[n] = b'0' + u8::truncate(v % 10usize);
        v = v / 10usize;
        n += 1usize;
    }
    while n > 0usize
        decreases n
    {
        n -= 1usize;
        out.push(digits[n] as char);
    }
}

// ---- Manifest Data Model (`tl.toml`) ----------------------------------------------------------------

/// `[package]` section of a `tl.toml` manifest.
pub struct PackageSpec {
    pub name: String,
    pub version: String,
    pub kind: String,
    pub entry: Option<String>,
}

impl Drop for PackageSpec {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let PackageSpec { name, version, kind, entry } = self;
        let _ = (name, version, kind, entry);
    }
}

/// One entry in `[dependencies]`: `name = { path = "..." }` or `name = "..."`.
pub struct DepSpec {
    pub name: String,
    pub path: String,
}

impl Drop for DepSpec {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let DepSpec { name, path } = self;
        let _ = (name, path);
    }
}

/// `[proof]` section of a `tl.toml` manifest.
pub struct ProofSpec {
    pub tactics: Vec<String>,
    pub default_tactic: Option<String>,
}

impl Drop for ProofSpec {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ProofSpec { tactics, default_tactic } = self;
        let _ = (tactics, default_tactic);
    }
}

/// `[inst]` section of a `tl.toml` manifest.
pub struct InstSpec {
    pub inline: Option<String>,
}

impl Drop for InstSpec {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let InstSpec { inline } = self;
        let _ = inline;
    }
}

/// `[pipeline]` section of a `tl.toml` manifest.
pub struct PipelineSpec {
    pub mir: Vec<String>,
    pub a64: Vec<String>,
    pub a64_emitter: Option<String>,
    pub x64: Vec<String>,
    pub x64_emitter: Option<String>,
    pub post_ra: Vec<String>,
    pub on_uncertified: Option<String>,
}

impl Drop for PipelineSpec {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let PipelineSpec { mir, a64, a64_emitter, x64, x64_emitter, post_ra, on_uncertified } =
            self;
        let _ = (mir, a64, a64_emitter, x64, x64_emitter, post_ra, on_uncertified);
    }
}

/// `[ratchets]` section of a `tl.toml` manifest.
pub struct RatchetSpec {
    pub dropped_passes: Option<u64>,
}

/// Complete parsed `tl.toml` manifest.
pub struct Manifest {
    pub manifest_path: String,
    pub root_dir: String,
    pub package: PackageSpec,
    pub dependencies: Vec<DepSpec>,
    pub proof: ProofSpec,
    pub inst: InstSpec,
    pub pipeline: PipelineSpec,
    pub ratchets: RatchetSpec,
}

impl Drop for Manifest {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let Manifest {
            manifest_path,
            root_dir,
            package,
            dependencies,
            proof,
            inst,
            pipeline,
            ratchets: _,
        } = self;
        let _ = (manifest_path, root_dir, package, dependencies, proof, inst, pipeline);
    }
}

// ---- General Single-Pass TOML Manifest Parser -------------------------------------------------------

/// Parsed TOML value for `tl.toml`.
enum TomlVal {
    Str(String),
    Int(u64),
    Bool(bool),
    StrArray(Vec<String>),
    InlineTable(Vec<(String, String)>),
}

impl Drop for TomlVal {
    effect E = Alloc;
    fn drop(self) with Alloc {
        match self {
            TomlVal::Str(s) => {
                let _ = s;
            }
            TomlVal::Int(_) => {}
            TomlVal::Bool(_) => {}
            TomlVal::StrArray(xs) => {
                let _ = xs;
            }
            TomlVal::InlineTable(kvs) => {
                let _ = kvs;
            }
        }
    }
}

/// Cursor over a UTF-8 TOML byte slice with line tracking.
struct TomlCursor {
    pos: usize,
    line: usize,
}

fn toml_err(manifest_path: &str, line: usize, msg: &str) -> String with Alloc {
    let mut s = String::from_str(manifest_path);
    s.push(':');
    push_usize_dec(&mut s, line);
    s.push_str(": ");
    s.push_str(msg);
    s
}

fn is_bare_key_byte(b: u8) -> bool {
    (b >= b'a' && b <= b'z')
        || (b >= b'A' && b <= b'Z')
        || (b >= b'0' && b <= b'9')
        || b == b'_'
        || b == b'-'
}

fn skip_ws_and_comments(bs: &[u8], cur: &mut TomlCursor) {
    while cur.pos < bs.len()
        decreases bs.len() - cur.pos
    {
        let b = bs[cur.pos];
        if b == b' ' || b == b'\t' || b == b'\r' {
            cur.pos += 1usize;
        } else if b == b'\n' {
            cur.pos += 1usize;
            cur.line += 1usize;
        } else if b == b'#' {
            while cur.pos < bs.len() && bs[cur.pos] != b'\n'
                decreases bs.len() - cur.pos
            {
                cur.pos += 1usize;
            }
        } else {
            break;
        }
    }
}

fn skip_horiz_ws(bs: &[u8], cur: &mut TomlCursor) {
    while cur.pos < bs.len()
        decreases bs.len() - cur.pos
    {
        let b = bs[cur.pos];
        if b == b' ' || b == b'\t' || b == b'\r' {
            cur.pos += 1usize;
        } else {
            break;
        }
    }
}

const BYTE_DQUOTE: u8 = 34u8;
const BYTE_SQUOTE: u8 = 39u8;
const BYTE_BSLASH: u8 = 92u8;

fn parse_toml_string(
    bs: &[u8],
    cur: &mut TomlCursor,
    manifest_path: &str,
) -> Result<String, String> with Alloc {
    if cur.pos >= bs.len() {
        return Result::Err(toml_err(manifest_path, cur.line, "expected string literal"));
    }
    let qbyte = bs[cur.pos];
    if qbyte != BYTE_DQUOTE && qbyte != BYTE_SQUOTE {
        return Result::Err(toml_err(manifest_path, cur.line, "expected quoted string"));
    }
    cur.pos += 1usize;
    let mut out: Vec<u8> = Vec::new();
    while cur.pos < bs.len()
        decreases bs.len() - cur.pos
    {
        let b = bs[cur.pos];
        if b == qbyte {
            cur.pos += 1usize;
            let res: Result<String, String> = match String::from_utf8(out) {
                Result::Ok(s) => Result::Ok(s),
                Result::Err(_) => {
                    Result::Err(toml_err(manifest_path, cur.line, "invalid UTF-8 in string"))
                }
            };
            return res;
        }
        if b == b'\n' {
            return Result::Err(toml_err(manifest_path, cur.line, "unterminated string literal"));
        }
        if qbyte == BYTE_DQUOTE && b == BYTE_BSLASH {
            cur.pos += 1usize;
            if cur.pos >= bs.len() {
                return Result::Err(toml_err(manifest_path, cur.line, "unterminated escape sequence"));
            }
            let esc = bs[cur.pos];
            cur.pos += 1usize;
            if esc == BYTE_DQUOTE {
                out.push(BYTE_DQUOTE);
            } else if esc == BYTE_BSLASH {
                out.push(BYTE_BSLASH);
            } else if esc == b'n' {
                out.push(b'\n');
            } else if esc == b'r' {
                out.push(b'\r');
            } else if esc == b't' {
                out.push(b'\t');
            } else {
                out.push(esc);
            }
        } else {
            out.push(b);
            cur.pos += 1usize;
        }
    }
    Result::Err(toml_err(manifest_path, cur.line, "unterminated string literal at EOF"))
}

fn parse_toml_key(
    bs: &[u8],
    cur: &mut TomlCursor,
    manifest_path: &str,
) -> Result<String, String> with Alloc {
    if cur.pos >= bs.len() {
        return Result::Err(toml_err(manifest_path, cur.line, "expected key"));
    }
    let b = bs[cur.pos];
    if b == BYTE_DQUOTE || b == BYTE_SQUOTE {
        return parse_toml_string(bs, cur, manifest_path);
    }
    let start = cur.pos;
    while cur.pos < bs.len() && is_bare_key_byte(bs[cur.pos])
        decreases bs.len() - cur.pos
    {
        cur.pos += 1usize;
    }
    if cur.pos == start {
        return Result::Err(toml_err(manifest_path, cur.line, "expected identifier key"));
    }
    Result::Ok(slice_to_string(bs, start, cur.pos))
}

fn parse_toml_array(
    bs: &[u8],
    cur: &mut TomlCursor,
    manifest_path: &str,
) -> Result<Vec<String>, String> with Alloc {
    cur.pos += 1usize; // consume '['
    let mut items: Vec<String> = Vec::new();
    loop
        decreases bs.len() - cur.pos
    {
        skip_ws_and_comments(bs, cur);
        if cur.pos >= bs.len() {
            return Result::Err(toml_err(manifest_path, cur.line, "unterminated array `[`"));
        }
        if bs[cur.pos] == b']' {
            cur.pos += 1usize;
            return Result::Ok(items);
        }
        let s = parse_toml_string(bs, cur, manifest_path)?;
        items.push(s);
        skip_ws_and_comments(bs, cur);
        if cur.pos < bs.len() && bs[cur.pos] == b',' {
            cur.pos += 1usize;
        } else if cur.pos < bs.len() && bs[cur.pos] == b']' {
            cur.pos += 1usize;
            return Result::Ok(items);
        } else {
            return Result::Err(toml_err(manifest_path, cur.line, "expected `,` or `]` in array"));
        }
    }
}

fn parse_toml_inline_table(
    bs: &[u8],
    cur: &mut TomlCursor,
    manifest_path: &str,
) -> Result<Vec<(String, String)>, String> with Alloc {
    cur.pos += 1usize; // consume '{'
    let mut pairs: Vec<(String, String)> = Vec::new();
    loop
        decreases bs.len() - cur.pos
    {
        skip_ws_and_comments(bs, cur);
        if cur.pos >= bs.len() {
            return Result::Err(toml_err(manifest_path, cur.line, "unterminated inline table `{`"));
        }
        if bs[cur.pos] == b'}' {
            cur.pos += 1usize;
            return Result::Ok(pairs);
        }
        let k = parse_toml_key(bs, cur, manifest_path)?;
        skip_horiz_ws(bs, cur);
        if cur.pos >= bs.len() || bs[cur.pos] != b'=' {
            return Result::Err(toml_err(manifest_path, cur.line, "expected `=` in inline table"));
        }
        cur.pos += 1usize;
        skip_horiz_ws(bs, cur);
        let v = if cur.pos < bs.len() && (bs[cur.pos] == BYTE_DQUOTE || bs[cur.pos] == BYTE_SQUOTE) {
            parse_toml_string(bs, cur, manifest_path)?
        } else {
            let vstart = cur.pos;
            while cur.pos < bs.len() && bs[cur.pos] != b',' && bs[cur.pos] != b'}' && bs[cur.pos] != b'\n'
                decreases bs.len() - cur.pos
            {
                cur.pos += 1usize;
            }
            slice_to_string(bs, vstart, cur.pos)
        };
        pairs.push((k, v));
        skip_ws_and_comments(bs, cur);
        if cur.pos < bs.len() && bs[cur.pos] == b',' {
            cur.pos += 1usize;
        } else if cur.pos < bs.len() && bs[cur.pos] == b'}' {
            cur.pos += 1usize;
            return Result::Ok(pairs);
        } else {
            return Result::Err(toml_err(manifest_path, cur.line, "expected `,` or `}` in inline table"));
        }
    }
}

fn parse_toml_value(
    bs: &[u8],
    cur: &mut TomlCursor,
    manifest_path: &str,
) -> Result<TomlVal, String> with Alloc {
    skip_horiz_ws(bs, cur);
    if cur.pos >= bs.len() {
        return Result::Err(toml_err(manifest_path, cur.line, "expected value after `=`"));
    }
    let b = bs[cur.pos];
    if b == BYTE_DQUOTE || b == BYTE_SQUOTE {
        let s = parse_toml_string(bs, cur, manifest_path)?;
        return Result::Ok(TomlVal::Str(s));
    }
    if b == b'[' {
        let xs = parse_toml_array(bs, cur, manifest_path)?;
        return Result::Ok(TomlVal::StrArray(xs));
    }
    if b == b'{' {
        let kvs = parse_toml_inline_table(bs, cur, manifest_path)?;
        return Result::Ok(TomlVal::InlineTable(kvs));
    }
    if b >= b'0' && b <= b'9' {
        let mut acc: u64 = 0u64;
        while cur.pos < bs.len()
            decreases bs.len() - cur.pos
        {
            let c = bs[cur.pos];
            if c == b'_' {
                cur.pos += 1usize;
                continue;
            }
            if c < b'0' || c > b'9' {
                break;
            }
            let d: u64 = (c - b'0') as u64;
            if acc > (u64::MAX - d) / 10u64 {
                return Result::Err(toml_err(manifest_path, cur.line, "integer literal overflow"));
            }
            acc = (acc * 10u64) + d;
            cur.pos += 1usize;
        }
        return Result::Ok(TomlVal::Int(acc));
    }
    let start = cur.pos;
    while cur.pos < bs.len() && is_bare_key_byte(bs[cur.pos])
        decreases bs.len() - cur.pos
    {
        cur.pos += 1usize;
    }
    let tok = slice_to_string(bs, start, cur.pos);
    if tok.as_str() == "true" {
        return Result::Ok(TomlVal::Bool(true));
    }
    if tok.as_str() == "false" {
        return Result::Ok(TomlVal::Bool(false));
    }
    Result::Err(toml_err(manifest_path, cur.line, "unexpected value token in manifest"))
}

/// Parses `src` as a Tactile `tl.toml` manifest located at `manifest_path`.
pub fn parse_manifest(src: &str, manifest_path: &str) -> Result<Manifest, String> with Alloc + div {
    let norm_path = path_normalize(manifest_path);
    let root_dir = path_dirname(norm_path.as_str());
    let mut pkg_name = String::new();
    let mut pkg_version = String::from_str("0.1.0");
    let mut pkg_kind = String::from_str("lib");
    let mut pkg_entry: Option<String> = Option::None;
    let mut deps: Vec<DepSpec> = Vec::new();
    let mut proof_tactics: Vec<String> = Vec::new();
    let mut proof_default: Option<String> = Option::None;
    let mut inst_inline: Option<String> = Option::None;
    let mut pipe_mir: Vec<String> = Vec::new();
    let mut pipe_a64: Vec<String> = Vec::new();
    let mut pipe_a64_emitter: Option<String> = Option::None;
    let mut pipe_x64: Vec<String> = Vec::new();
    let mut pipe_x64_emitter: Option<String> = Option::None;
    let mut pipe_post_ra: Vec<String> = Vec::new();
    let mut pipe_on_uncertified: Option<String> = Option::None;
    let mut dropped_passes: Option<u64> = Option::None;

    let bs = src.as_bytes();
    let mut cur = TomlCursor { pos: 0usize, line: 1usize };
    let mut section = String::new();

    while cur.pos < bs.len() {
        skip_ws_and_comments(bs, &mut cur);
        if cur.pos >= bs.len() {
            break;
        }
        if bs[cur.pos] == b'[' {
            cur.pos += 1usize;
            skip_horiz_ws(bs, &mut cur);
            let sec_name = parse_toml_key(bs, &mut cur, manifest_path)?;
            skip_horiz_ws(bs, &mut cur);
            if cur.pos >= bs.len() || bs[cur.pos] != b']' {
                return Result::Err(toml_err(manifest_path, cur.line, "expected `]` after section header"));
            }
            cur.pos += 1usize;
            section = sec_name;
            continue;
        }
        let key = parse_toml_key(bs, &mut cur, manifest_path)?;
        let key_line = cur.line;
        skip_horiz_ws(bs, &mut cur);
        if cur.pos >= bs.len() || bs[cur.pos] != b'=' {
            return Result::Err(toml_err(manifest_path, key_line, "expected `=` after key"));
        }
        cur.pos += 1usize;
        let val = parse_toml_value(bs, &mut cur, manifest_path)?;
        let sec = section.as_str();
        let ks = key.as_str();

        if sec == "package" {
            if ks == "name" {
                match val {
                    TomlVal::Str(s) => pkg_name = s,
                    _ => return Result::Err(toml_err(manifest_path, key_line, "`package.name` must be a string")),
                }
            } else if ks == "version" {
                match val {
                    TomlVal::Str(s) => pkg_version = s,
                    _ => return Result::Err(toml_err(manifest_path, key_line, "`package.version` must be a string")),
                }
            } else if ks == "kind" {
                match val {
                    TomlVal::Str(s) => pkg_kind = s,
                    _ => return Result::Err(toml_err(manifest_path, key_line, "`package.kind` must be a string")),
                }
            } else if ks == "entry" {
                match val {
                    TomlVal::Str(s) => pkg_entry = Option::Some(s),
                    _ => return Result::Err(toml_err(manifest_path, key_line, "`package.entry` must be a string")),
                }
            }
        } else if sec == "dependencies" {
            match val {
                TomlVal::Str(p) => {
                    deps.push(DepSpec { name: key, path: p });
                }
                TomlVal::InlineTable(kvs) => {
                    let mut found_path: Option<String> = Option::None;
                    for kv_i in 0usize..kvs.len() {
                        if kvs[kv_i].0.as_str() == "path" {
                            found_path = Option::Some(kvs[kv_i].1.clone());
                        }
                    }
                    match found_path {
                        Option::Some(p) => deps.push(DepSpec { name: key, path: p }),
                        Option::None => {
                            return Result::Err(toml_err(
                                manifest_path,
                                key_line,
                                "dependency inline table missing `path`",
                            ));
                        }
                    }
                }
                _ => {
                    return Result::Err(toml_err(
                        manifest_path,
                        key_line,
                        "dependency value must be a path string or `{ path = \"...\" }`",
                    ));
                }
            }
        } else if sec == "proof" {
            if ks == "tactics" {
                match val {
                    TomlVal::StrArray(xs) => proof_tactics = xs,
                    _ => return Result::Err(toml_err(manifest_path, key_line, "`proof.tactics` must be a string array")),
                }
            } else if ks == "default" {
                match val {
                    TomlVal::Str(s) => proof_default = Option::Some(s),
                    _ => return Result::Err(toml_err(manifest_path, key_line, "`proof.default` must be a string")),
                }
            }
        } else if sec == "inst" {
            if ks == "inline" {
                match val {
                    TomlVal::Str(s) => inst_inline = Option::Some(s),
                    _ => return Result::Err(toml_err(manifest_path, key_line, "`inst.inline` must be a string")),
                }
            }
        } else if sec == "pipeline" {
            if ks == "mir" {
                match val {
                    TomlVal::StrArray(xs) => pipe_mir = xs,
                    _ => return Result::Err(toml_err(manifest_path, key_line, "`pipeline.mir` must be a string array")),
                }
            } else if ks == "a64" {
                match val {
                    TomlVal::StrArray(xs) => pipe_a64 = xs,
                    _ => return Result::Err(toml_err(manifest_path, key_line, "`pipeline.a64` must be a string array")),
                }
            } else if ks == "a64_emitter" {
                match val {
                    TomlVal::Str(s) => pipe_a64_emitter = Option::Some(s),
                    _ => return Result::Err(toml_err(manifest_path, key_line, "`pipeline.a64_emitter` must be a string")),
                }
            } else if ks == "x64" {
                match val {
                    TomlVal::StrArray(xs) => pipe_x64 = xs,
                    _ => return Result::Err(toml_err(manifest_path, key_line, "`pipeline.x64` must be a string array")),
                }
            } else if ks == "x64_emitter" {
                match val {
                    TomlVal::Str(s) => pipe_x64_emitter = Option::Some(s),
                    _ => return Result::Err(toml_err(manifest_path, key_line, "`pipeline.x64_emitter` must be a string")),
                }
            } else if ks == "post_ra" {
                match val {
                    TomlVal::StrArray(xs) => pipe_post_ra = xs,
                    _ => return Result::Err(toml_err(manifest_path, key_line, "`pipeline.post_ra` must be a string array")),
                }
            } else if ks == "on_uncertified" {
                match val {
                    TomlVal::Str(s) => pipe_on_uncertified = Option::Some(s),
                    _ => return Result::Err(toml_err(manifest_path, key_line, "`pipeline.on_uncertified` must be a string")),
                }
            }
        } else if sec == "ratchets" {
            if ks == "dropped_passes" {
                match val {
                    TomlVal::Int(n) => dropped_passes = Option::Some(n),
                    _ => return Result::Err(toml_err(manifest_path, key_line, "`ratchets.dropped_passes` must be an integer")),
                }
            }
        }
    }

    if pkg_name.is_empty() {
        pkg_name = path_basename(root_dir.as_str());
    }

    Result::Ok(Manifest {
        manifest_path: norm_path,
        root_dir,
        package: PackageSpec {
            name: pkg_name,
            version: pkg_version,
            kind: pkg_kind,
            entry: pkg_entry,
        },
        dependencies: deps,
        proof: ProofSpec {
            tactics: proof_tactics,
            default_tactic: proof_default,
        },
        inst: InstSpec { inline: inst_inline },
        pipeline: PipelineSpec {
            mir: pipe_mir,
            a64: pipe_a64,
            a64_emitter: pipe_a64_emitter,
            x64: pipe_x64,
            x64_emitter: pipe_x64_emitter,
            post_ra: pipe_post_ra,
            on_uncertified: pipe_on_uncertified,
        },
        ratchets: RatchetSpec { dropped_passes },
    })
}

// ---- Fast O(1) Cross-Crate Export Index (`ExternCrateIndex`) ----------------------------------------

/// Kind of exported declaration in `ExternCrateIndex`.
#[derive(Copy, Eq)]
pub enum ExportKind {
    Fn,
    AsmFn,
    Law,
    Struct,
    Enum,
    TypeAlias,
    Trait,
    Effect,
    EffectAlias,
    Const,
    Module,
    ReExport,
    Attribute,
}

/// Visibility summary of an exported declaration.
#[derive(Copy, Eq)]
pub enum ExportVis {
    Private,
    PubCrate,
    Pub,
}

/// Exported item metadata stored in `ExternCrateIndex::items`.
pub struct ExportedItem {
    pub name: String,
    pub mod_path: String,
    pub kind: ExportKind,
    pub def_id: DefId,
    pub vis: ExportVis,
    pub is_open: bool,
    pub is_ghost: bool,
    pub is_tactic: bool,
    pub is_rule: bool,
}

impl Drop for ExportedItem {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ExportedItem {
            name,
            mod_path,
            kind: _,
            def_id: _,
            vis: _,
            is_open: _,
            is_ghost: _,
            is_tactic: _,
            is_rule: _,
        } = self;
        let _ = (name, mod_path);
    }
}

/// Per-module O(1) item export table.
pub struct ModuleExports {
    pub mod_path: String,
    pub file_id: FileId,
    pub items: HashMap<String, usize>,
    pub has_pub_glob: bool,
}

impl Drop for ModuleExports {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ModuleExports { mod_path, file_id: _, items, has_pub_glob: _ } = self;
        let _ = (mod_path, items);
    }
}

/// Per-crate O(1) module & item export table.
pub struct CrateExports {
    pub crate_name: String,
    pub crate_id: CrateId,
    pub root_dir: String,
    pub mod_by_path: HashMap<String, usize>,
    pub modules: Vec<ModuleExports>,
    pub root_items: HashMap<String, usize>,
    pub submod_names: HashMap<String, bool>,
}

impl Drop for CrateExports {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CrateExports {
            crate_name,
            crate_id: _,
            root_dir,
            mod_by_path,
            modules,
            root_items,
            submod_names,
        } = self;
        let _ = (crate_name, root_dir, mod_by_path, modules, root_items, submod_names);
    }
}

/// Whole-workspace O(1) `HashMap`-indexed export summary across all loaded crates.
pub struct ExternCrateIndex {
    pub items: Vec<ExportedItem>,
    pub crates: Vec<CrateExports>,
    pub crate_by_name: HashMap<String, usize>,
}

impl Drop for ExternCrateIndex {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ExternCrateIndex { items, crates, crate_by_name } = self;
        let _ = (items, crates, crate_by_name);
    }
}

impl ExternCrateIndex {
    /// Creates an empty `ExternCrateIndex`.
    pub fn new() -> ExternCrateIndex {
        ExternCrateIndex {
            items: Vec::new(),
            crates: Vec::new(),
            crate_by_name: HashMap::new(),
        }
    }

    /// Number of distinct crates indexed.
    pub fn crate_count(&self) -> usize {
        self.crates.len()
    }

    /// Total number of exported declarations indexed across all crates.
    pub fn item_count(&self) -> usize {
        self.items.len()
    }

    /// Returns `true` iff a crate named or aliased as `crate_name` is loaded.
    pub fn has_crate(&self, crate_name: &str) -> bool with Alloc {
        let key = String::from_str(crate_name);
        self.crate_by_name.contains_key(&key)
    }

    /// Returns `true` iff `mod_path` (e.g. `"alloc::vec"` or `"os"`) is a module or module prefix in `crate_name`.
    pub fn has_module(&self, crate_name: &str, mod_path: &str) -> bool with Alloc {
        let ckey = String::from_str(crate_name);
        let Option::Some(cidx_ref) = self.crate_by_name.get(&ckey) else {
            return false;
        };
        let cidx = *cidx_ref;
        if mod_path.len() == 0usize {
            return true;
        }
        let mkey = String::from_str(mod_path);
        self.crates[cidx].mod_by_path.contains_key(&mkey)
            || self.crates[cidx].submod_names.contains_key(&mkey)
    }

    /// O(1) lookup by `(crate_name, mod_path, item_name)`.
    pub fn lookup_item(
        &self,
        crate_name: &str,
        mod_path: &str,
        item_name: &str,
    ) -> Option<&ExportedItem> with Alloc {
        let ckey = String::from_str(crate_name);
        let Option::Some(cidx_ref) = self.crate_by_name.get(&ckey) else {
            return Option::None;
        };
        self.lookup_item_in_crate(*cidx_ref, mod_path, item_name)
    }

    /// O(1) lookup by `(crate_idx, mod_path, item_name)`.
    pub fn lookup_item_in_crate(
        &self,
        crate_idx: usize,
        mod_path: &str,
        item_name: &str,
    ) -> Option<&ExportedItem> with Alloc {
        if crate_idx >= self.crates.len() {
            return Option::None;
        }
        let ikey = String::from_str(item_name);
        if mod_path.len() == 0usize {
            match self.crates[crate_idx].root_items.get(&ikey) {
                Option::Some(idx_ref) => return Option::Some(&self.items[*idx_ref]),
                Option::None => return Option::None,
            }
        }
        let mkey = String::from_str(mod_path);
        match self.crates[crate_idx].mod_by_path.get(&mkey) {
            Option::Some(midx_ref) => {
                match self.crates[crate_idx].modules[*midx_ref].items.get(&ikey) {
                    Option::Some(idx_ref) => Option::Some(&self.items[*idx_ref]),
                    Option::None => Option::None,
                }
            }
            Option::None => Option::None,
        }
    }

    /// O(1) lookup of a `::`-separated path such as `"crate_a::sub::mod_b::ItemName"`.
    pub fn lookup_full_path(&self, full_path: &str) -> Option<&ExportedItem> with Alloc {
        let bs = full_path.as_bytes();
        let mut first_sep: Option<usize> = Option::None;
        let mut last_sep: Option<usize> = Option::None;
        let mut i: usize = 0usize;
        while i + 1usize < bs.len()
            decreases bs.len() - i
        {
            if bs[i] == b':' && bs[i + 1usize] == b':' {
                if first_sep.is_none() {
                    first_sep = Option::Some(i);
                }
                last_sep = Option::Some(i);
                i += 2usize;
            } else {
                i += 1usize;
            }
        }
        let Option::Some(fsep) = first_sep else {
            return Option::None;
        };
        let Option::Some(lsep) = last_sep else {
            return Option::None;
        };
        let crate_name = slice_to_string(bs, 0usize, fsep);
        let item_name = slice_to_string(bs, lsep + 2usize, bs.len());
        let mod_path = if fsep == lsep {
            String::new()
        } else {
            slice_to_string(bs, fsep + 2usize, lsep)
        };
        self.lookup_item(crate_name.as_str(), mod_path.as_str(), item_name.as_str())
    }
}

// ---- Loaded Crate & Workspace Structures ------------------------------------------------------------

/// One parsed source file belonging to a `LoadedCrate`.
pub struct LoadedFile {
    pub file_id: FileId,
    pub path: String,
    pub rel_path: String,
    pub mod_path: Vec<String>,
    pub mod_path_str: String,
    pub source: String,
    pub line_count: usize,
    pub lex_errors: usize,
    pub parse_errors: usize,
    /// The first lex or parse error as `path[:line]: message`; empty when the file is clean.
    pub first_error: String,
    pub ast: AstFile,
    pub mod_decls: Vec<String>,
}

impl Drop for LoadedFile {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let LoadedFile {
            file_id: _,
            path,
            rel_path,
            mod_path,
            mod_path_str,
            source,
            line_count: _,
            lex_errors: _,
            parse_errors: _,
            first_error,
            ast,
            mod_decls,
        } = self;
        let _ = (path, rel_path, mod_path, mod_path_str, source, ast, mod_decls, first_error);
    }
}

/// One loaded and parsed crate with its shared `AstArena`.
pub struct LoadedCrate {
    pub crate_id: CrateId,
    pub name: String,
    pub aliases: Vec<String>,
    pub root_dir: String,
    pub manifest: Option<Manifest>,
    pub dep_names: Vec<String>,
    pub dep_crate_ids: Vec<CrateId>,
    pub is_root: bool,
    pub entry_rel_path: Option<String>,
    pub files: Vec<LoadedFile>,
    pub arena: AstArena,
    pub total_lines: usize,
    pub total_bytes: usize,
    pub lex_errors: usize,
    pub parse_errors: usize,
}

impl Drop for LoadedCrate {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let LoadedCrate {
            crate_id: _,
            name,
            aliases,
            root_dir,
            manifest,
            dep_names,
            dep_crate_ids,
            is_root: _,
            entry_rel_path,
            files,
            arena,
            total_lines: _,
            total_bytes: _,
            lex_errors: _,
            parse_errors: _,
        } = self;
        let _ = (name, aliases, root_dir, manifest, dep_names, dep_crate_ids, entry_rel_path, files, arena);
    }
}

/// Complete recursively loaded workspace in deterministic topological crate order.
pub struct LoadedWorkspace {
    pub root_manifest: Manifest,
    pub root_crate_idx: usize,
    pub crates: Vec<LoadedCrate>,
    pub dir_to_crate: HashMap<String, usize>,
    pub exports: ExternCrateIndex,
    pub total_files: usize,
    pub total_lines: usize,
    pub total_bytes: usize,
    pub total_lex_errors: usize,
    pub total_parse_errors: usize,
    pub load_us: u64,
}

impl Drop for LoadedWorkspace {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let LoadedWorkspace {
            root_manifest,
            root_crate_idx: _,
            crates,
            dir_to_crate,
            exports,
            total_files: _,
            total_lines: _,
            total_bytes: _,
            total_lex_errors: _,
            total_parse_errors: _,
            load_us: _,
        } = self;
        let _ = (root_manifest, crates, dir_to_crate, exports);
    }
}

// ---- AST Span, Attribute, & Module-Path Helpers -----------------------------------------------------

/// Extracts raw identifier text from `span` in `src`, stripping any leading `r#` raw-ident prefix.
fn span_ident_string(src: &str, span: Span) -> String with Alloc {
    let bs = src.as_bytes();
    let lo = span.lo as usize;
    let hi = span.hi as usize;
    if lo >= hi || hi > bs.len() {
        return String::new();
    }
    if hi - lo >= 2usize && bs[lo] == b'r' && bs[lo + 1usize] == b'#' {
        slice_to_string(bs, lo + 2usize, hi)
    } else {
        slice_to_string(bs, lo, hi)
    }
}

/// Extracts identifier text from a `DeclIdent` (empty string for quote splices).
fn decl_ident_string(src: &str, id: DeclIdent) -> String with Alloc {
    match id {
        DeclIdent::Ident(sp) => span_ident_string(src, sp),
        DeclIdent::Splice(_) => String::new(),
    }
}

/// Extracts a `PathSegKind` segment as its canonical string name.
fn path_seg_string(src: &str, seg: PathSegKind) -> String with Alloc {
    match seg {
        PathSegKind::Ident(sp) => span_ident_string(src, sp),
        PathSegKind::SelfLower(_) => String::from_str("self"),
        PathSegKind::SelfUpper(_) => String::from_str("Self"),
        PathSegKind::Super(_) => String::from_str("super"),
        PathSegKind::Crate(_) => String::from_str("crate"),
        PathSegKind::Label(sp) => span_ident_string(src, sp),
    }
}

/// Checks whether an item's outer attributes carry `#[tactic]`, `#[rule]`/`#[simp]`, or
/// `#[attribute(<name>, ...)]` (returning the declared library-attribute name when present).
fn scan_item_attrs(
    src: &str,
    arena: &AstArena,
    attrs_lo: u32,
    attrs_len: u32,
) -> (bool, bool, Option<String>) with Alloc {
    let mut is_tactic = false;
    let mut is_rule = false;
    let mut attr_decl_name: Option<String> = Option::None;
    for i in 0u32..attrs_len {
        let aid = std::alloc::arena::Id::<AttrAst>::from_raw(attrs_lo + i);
        match arena.attrs.get(aid) {
            Option::Some(attr) => {
                if attr.path.segs.len() > 0usize {
                    let last = attr.path.segs[attr.path.segs.len() - 1usize];
                    let nm = path_seg_string(src, last);
                    if nm.as_str() == "tactic" {
                        is_tactic = true;
                    } else if nm.as_str() == "rule" || nm.as_str() == "simp" {
                        is_rule = true;
                    } else if nm.as_str() == "attribute" {
                        match &attr.args {
                            Option::Some(args) => {
                                if args.len() > 0usize {
                                    match &args[0usize] {
                                        AttrArgAst::Pos(eid) => match arena.exprs.get(*eid) {
                                            Option::Some(ex) => match &ex.kind {
                                                ExprKind::Path(tp) => {
                                                    if tp.segs.len() > 0usize {
                                                        let aname = path_seg_string(
                                                            src,
                                                            tp.segs[tp.segs.len() - 1usize].kind,
                                                        );
                                                        if !aname.is_empty() {
                                                            attr_decl_name = Option::Some(aname);
                                                        }
                                                    }
                                                }
                                                _ => {}
                                            },
                                            Option::None => {}
                                        },
                                        _ => {}
                                    }
                                }
                            }
                            Option::None => {}
                        }
                    }
                }
            }
            Option::None => {}
        }
    }
    (is_tactic, is_rule, attr_decl_name)
}

/// Counts newline-separated lines in `src`.
fn count_lines(src: &str) -> usize {
    let bs = src.as_bytes();
    if bs.len() == 0usize {
        return 0usize;
    }
    let mut lines: usize = 1usize;
    for i in 0usize..bs.len() {
        if bs[i] == b'\n' {
            lines += 1usize;
        }
    }
    lines
}

/// Converts a crate-relative `.tl` path (e.g. `"alloc/vec.tl"`) into module path segments & `"::"` string.
fn rel_path_to_mod_path(rel_path: &str) -> (Vec<String>, String) with Alloc {
    let bs = rel_path.as_bytes();
    let end = if has_tl_ext(rel_path) { bs.len() - 3usize } else { bs.len() };
    let mut segs: Vec<String> = Vec::new();
    let mut joined = String::with_capacity(end + 8usize);
    let mut i: usize = 0usize;
    while i < end
        decreases end - i
    {
        while i < end && bs[i] == b'/'
            decreases end - i
        {
            i += 1usize;
        }
        let start = i;
        while i < end && bs[i] != b'/'
            decreases end - i
        {
            i += 1usize;
        }
        if i > start {
            let seg = slice_to_string(bs, start, i);
            if joined.len() > 0usize {
                joined.push_str("::");
            }
            joined.push_str(seg.as_str());
            segs.push(seg);
        }
    }
    (segs, joined)
}

/// Returns `true` iff directory entry `name` should be skipped during recursive `.tl` module discovery.
fn is_skipped_dir_name(name: &str) -> bool {
    let bs = name.as_bytes();
    if bs.len() == 0usize || bs[0usize] == b'.' {
        return true;
    }
    name == "lean"
        || name == "bundles"
        || name == "fixtures"
        || name == "pending"
        || name == "seeds"
        || name == "bench"
        || name == "tests"
        || name == "examples"
}

/// Recursively discovers all `.tl` files under `dir` in deterministic sorted order,
/// rejecting any file named `mod.tl`.
fn discover_tl_files_rec(
    root_dir: &str,
    rel_prefix: &str,
    out: &mut Vec<String>,
) -> Result<(), String> with World + Alloc + div {
    let cur_dir = if rel_prefix.len() == 0usize {
        String::from_str(root_dir)
    } else {
        path_join(root_dir, rel_prefix)
    };
    let entries = match read_dir_entries(cur_dir.as_str()) {
        Result::Ok(es) => es,
        Result::Err(_) => {
            let mut msg = String::from_str("failed to read directory: ");
            msg.push_str(cur_dir.as_str());
            return Result::Err(msg);
        }
    };
    for i in 0usize..entries.len() {
        let name = entries[i].0.as_str();
        let is_dir = entries[i].1;
        if is_dir {
            if is_skipped_dir_name(name) {
                continue;
            }
            let next_rel = if rel_prefix.len() == 0usize {
                String::from_str(name)
            } else {
                path_join(rel_prefix, name)
            };
            // A nested package's files are that package's, not this crate's.
            let nested = path_join(path_join(root_dir, next_rel.as_str()).as_str(), "tl.toml");
            if fs_exists(nested.as_str()) {
                continue;
            }
            discover_tl_files_rec(root_dir, next_rel.as_str(), out)?;
        } else if has_tl_ext(name) {
            if name == "mod.tl" {
                let bad_path = if rel_prefix.len() == 0usize {
                    path_join(root_dir, name)
                } else {
                    path_join(cur_dir.as_str(), name)
                };
                let mut msg = String::from_str("forbidden module layout `mod.tl` at ");
                msg.push_str(bad_path.as_str());
                msg.push_str(" (Tactile uses `<name>.tl` + `<name>/`)");
                return Result::Err(msg);
            }
            let file_rel = if rel_prefix.len() == 0usize {
                String::from_str(name)
            } else {
                path_join(rel_prefix, name)
            };
            out.push(file_rel);
        }
    }
    Result::Ok(())
}

/// Records `d` in `first` unless an earlier error is already there.
pub fn note_syntax_error(first: &mut String, path: &str, src: &[u8], d: &Diagnostic) with Alloc {
    if !first.is_empty() {
        return;
    }
    first.push_str(path);
    if let Option::Some(sp) = &d.span {
        let mut line = sp.line as usize;
        if line == 0usize {
            // A parser span: `col` holds the 1-based byte offset.
            line = 1usize;
            let offset = if sp.col > 0u32 { (sp.col - 1u32) as usize } else { 0usize };
            for i in 0usize..src.len() {
                if i < offset && src[i] == b'\n' && line < src.len() {
                    line += 1usize;
                }
            }
        }
        first.push(':');
        push_usize_dec(first, line);
    }
    first.push_str(": ");
    first.push_str(d.message.as_str());
}

/// The refusal for a workspace holding a file that did not lex or parse. Code generation must
/// stop on it: error recovery leaves out source that would otherwise vanish from the program.
pub fn workspace_syntax_error(ws: &LoadedWorkspace) -> Option<String> with Alloc {
    for ci in 0usize..ws.crates.len() {
        for fi in 0usize..ws.crates[ci].files.len() {
            let f = &ws.crates[ci].files[fi];
            if f.lex_errors > 0usize || f.parse_errors > 0usize {
                let mut msg = String::from_str("syntax error: ");
                if f.first_error.is_empty() {
                    msg.push_str(f.path.as_str());
                } else {
                    msg.push_str(f.first_error.as_str());
                }
                return Option::Some(msg);
            }
        }
    }
    Option::None
}

/// Lexes and parses one `.tl` file into `arena`, returning a `LoadedFile`.
fn load_and_parse_one_file(
    file_id: FileId,
    abs_path: &str,
    rel_path: &str,
    arena: &mut AstArena,
) -> Result<LoadedFile, String> with World + Alloc + div {
    let source = match read_to_string(abs_path) {
        Result::Ok(s) => s,
        Result::Err(_) => {
            let mut msg = String::from_str("failed to read source file: ");
            msg.push_str(abs_path);
            return Result::Err(msg);
        }
    };
    let line_count = count_lines(source.as_str());
    let src_bytes = source.as_bytes();
    let src_digest = blake3_hash(src_bytes);

    let mut first_error = String::new();
    let mut lex_errors: usize = 0usize;
    let lex_res: Result<LexOutput, LexErr> = handle {
        let out = handle {
            lex(file_id, src_digest.copy(), src_bytes)
        } with {
            Diag::report(d) => {
                if d.severity == DiagSeverity::Error {
                    note_syntax_error(&mut first_error, abs_path, src_bytes, &d);
                    lex_errors += 1usize;
                }
                resume
            }
        };
        Result::Ok(out)
    } with {
        Fail::fail(e) => Result::Err(e),
    };

    let mut parse_errors: usize = 0usize;
    let ast = match &lex_res {
        Result::Ok(lex_out) => {
            let pr: Result<AstFile, ParseErr> = handle {
                let out = handle {
                    let mut parser = Parser::new(lex_out);
                    parser.parse_source_file(arena, src_bytes)
                } with {
                    Diag::report(d) => {
                        if d.severity == DiagSeverity::Error {
                            note_syntax_error(&mut first_error, abs_path, src_bytes, &d);
                            parse_errors += 1usize;
                        }
                        resume
                    }
                };
                Result::Ok(out)
            } with {
                Fail::fail(e) => Result::Err(e),
            };
            match pr {
                Result::Ok(f) => f,
                Result::Err(_) => {
                    parse_errors += 1usize;
                    AstFile {
                        file: file_id,
                        inner_docs: Vec::new(),
                        inner_attrs: std::alloc::arena::IdRange::empty(),
                        items: std::alloc::arena::IdRange::empty(),
                    }
                }
            }
        }
        Result::Err(_) => {
            lex_errors += 1usize;
            AstFile {
                file: file_id,
                inner_docs: Vec::new(),
                inner_attrs: std::alloc::arena::IdRange::empty(),
                items: std::alloc::arena::IdRange::empty(),
            }
        }
    };

    // Collect out-of-line `mod foo;` declarations in source order.
    let mut mod_decls: Vec<String> = Vec::new();
    for i in 0u32..ast.items.len() {
        let iid = ast.items.at(i);
        match arena.items.get(iid) {
            Option::Some(it) => match &it.kind {
                ItemKind::Mod(m) => {
                    if m.inline_body.is_none() {
                        let mname = decl_ident_string(source.as_str(), m.name);
                        if !mname.is_empty() {
                            mod_decls.push(mname);
                        }
                    }
                }
                _ => {}
            },
            Option::None => {}
        }
    }

    let (mod_path, mod_path_str) = rel_path_to_mod_path(rel_path);
    Result::Ok(LoadedFile {
        file_id,
        path: String::from_str(abs_path),
        rel_path: String::from_str(rel_path),
        mod_path,
        mod_path_str,
        source,
        line_count,
        lex_errors,
        parse_errors,
        first_error,
        ast,
        mod_decls,
    })
}

/// Recursively loads explicit `mod foo;` child files in declaration order so `files[1..]` aligns
/// with `Resolver::resolve_crate`.
fn load_explicit_mod_children(
    root_dir: &str,
    parent_file_idx: usize,
    is_crate_entry: bool,
    files: &mut Vec<LoadedFile>,
    arena: &mut AstArena,
    loaded_rel: &mut HashMap<String, bool>,
    next_file_id: &mut u32,
) -> Result<(), String> with World + Alloc + div {
    let decl_count = files[parent_file_idx].mod_decls.len();
    if decl_count == 0usize {
        return Result::Ok(());
    }
    let parent_rel = files[parent_file_idx].rel_path.clone();
    let parent_dir = if is_crate_entry {
        path_dirname(parent_rel.as_str())
    } else {
        let bs = parent_rel.as_bytes();
        let end = if has_tl_ext(parent_rel.as_str()) { bs.len() - 3usize } else { bs.len() };
        slice_to_string(bs, 0usize, end)
    };
    let mut decls_copy: Vec<String> = Vec::with_capacity(decl_count);
    for d in 0usize..decl_count {
        decls_copy.push(files[parent_file_idx].mod_decls[d].clone());
    }
    for d in 0usize..decls_copy.len() {
        let mname = decls_copy[d].as_str();
        if mname == "mod" {
            let mut msg = String::from_str("forbidden `mod mod;` declaration in ");
            msg.push_str(files[parent_file_idx].path.as_str());
            return Result::Err(msg);
        }
        let mut child_file = String::with_capacity(mname.len() + 3usize);
        child_file.push_str(mname);
        child_file.push_str(".tl");
        let child_rel_raw = if parent_dir.as_str() == "." || parent_dir.is_empty() {
            child_file
        } else {
            path_join(parent_dir.as_str(), child_file.as_str())
        };
        let child_rel = path_normalize(child_rel_raw.as_str());
        if loaded_rel.contains_key(&child_rel) {
            continue;
        }
        let child_abs = path_normalize(path_join(root_dir, child_rel.as_str()).as_str());
        if fs_exists(child_abs.as_str()) {
            let fid = FileId::from_raw(*next_file_id);
            *next_file_id += 1u32;
            let lf = load_and_parse_one_file(fid, child_abs.as_str(), child_rel.as_str(), arena)?;
            let _ = loaded_rel.insert(child_rel, true);
            let child_idx = files.len();
            files.push(lf);
            load_explicit_mod_children(
                root_dir,
                child_idx,
                false,
                files,
                arena,
                loaded_rel,
                next_file_id,
            )?;
        }
    }
    Result::Ok(())
}

// ---- Indexing Declarations & `pub use` Re-exports into `ExternCrateIndex` ---------------------------

/// Flattens a `UseTree` into `(full_path_segments, bound_leaf_name_opt, is_glob)` entries.
struct FlatUseEntry {
    pub segs: Vec<String>,
    pub bound_name: String,
    pub is_glob: bool,
    pub is_underscore: bool,
}

impl Drop for FlatUseEntry {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let FlatUseEntry { segs, bound_name, is_glob: _, is_underscore: _ } = self;
        let _ = (segs, bound_name);
    }
}

fn flatten_use_tree_rec(
    src: &str,
    tree: &UseTree,
    prefix: &Vec<String>,
    out: &mut Vec<FlatUseEntry>,
) with Alloc + div {
    let mut cur: Vec<String> = Vec::with_capacity(prefix.len() + tree.prefix.segs.len());
    for i in 0usize..prefix.len() {
        cur.push(prefix[i].clone());
    }
    for i in 0usize..tree.prefix.segs.len() {
        cur.push(path_seg_string(src, tree.prefix.segs[i]));
    }
    match &tree.kind {
        UseTreeKind::Simple => {
            if cur.len() > 0usize {
                // Handle `use foo::bar::{self}` where the trailing segment is `self`.
                let last_is_self = cur.len() >= 2usize && cur[cur.len() - 1usize].as_str() == "self";
                if last_is_self {
                    let _ = cur.pop();
                }
                let bound = cur[cur.len() - 1usize].clone();
                out.push(FlatUseEntry {
                    segs: cur,
                    bound_name: bound,
                    is_glob: false,
                    is_underscore: false,
                });
            }
        }
        UseTreeKind::Alias { alias, is_underscore } => {
            if cur.len() > 0usize {
                let last_is_self = cur.len() >= 2usize && cur[cur.len() - 1usize].as_str() == "self";
                if last_is_self {
                    let _ = cur.pop();
                }
                let bound = if *is_underscore {
                    String::from_str("_")
                } else {
                    span_ident_string(src, *alias)
                };
                out.push(FlatUseEntry {
                    segs: cur,
                    bound_name: bound,
                    is_glob: false,
                    is_underscore: *is_underscore,
                });
            }
        }
        UseTreeKind::Glob => {
            out.push(FlatUseEntry {
                segs: cur,
                bound_name: String::from_str("*"),
                is_glob: true,
                is_underscore: false,
            });
        }
        UseTreeKind::Group(children) => {
            for c in 0usize..children.len() {
                flatten_use_tree_rec(src, &children[c], &cur, out);
            }
        }
    }
}

/// Inserts a module path and all of its parent prefixes into `CrateExports::submod_names`.
fn register_submod_prefixes(ce: &mut CrateExports, mod_path: &Vec<String>) with Alloc {
    let mut acc = String::new();
    for i in 0usize..mod_path.len() {
        if i > 0usize {
            acc.push_str("::");
        }
        acc.push_str(mod_path[i].as_str());
        if !ce.submod_names.contains_key(&acc) {
            let _ = ce.submod_names.insert(acc.clone(), true);
        }
    }
}

/// Ensures a `ModuleExports` slot exists for `mod_path_str` and returns its index in `ce.modules`.
fn ensure_module_exports(
    ce: &mut CrateExports,
    mod_path_str: &str,
    file_id: FileId,
) -> usize with Alloc {
    let mkey = String::from_str(mod_path_str);
    match ce.mod_by_path.get(&mkey) {
        Option::Some(idx_ref) => *idx_ref,
        Option::None => {
            let idx = ce.modules.len();
            ce.modules.push(ModuleExports {
                mod_path: mkey.clone(),
                file_id,
                items: HashMap::new(),
                has_pub_glob: false,
            });
            let _ = ce.mod_by_path.insert(mkey, idx);
            idx
        }
    }
}

/// Indexes all items inside an `IdRange<Item>` belonging to module `mod_path_str` of crate `cidx`.
fn index_item_range(
    exports: &mut ExternCrateIndex,
    cidx: usize,
    crate_id: CrateId,
    next_def_local: &mut u32,
    file_id: FileId,
    src: &str,
    arena: &AstArena,
    mod_path_str: &str,
    export_to_root: bool,
    items_lo: u32,
    items_len: u32,
) with Alloc + div {
    let midx = ensure_module_exports(&mut exports.crates[cidx], mod_path_str, file_id);
    for i in 0u32..items_len {
        let iid = std::alloc::arena::Id::<Item>::from_raw(items_lo + i);
        let Option::Some(it) = arena.items.get(iid) else {
            continue;
        };
        let vis = match &it.mods.vis {
            VisAst::Pub(_) => ExportVis::Pub,
            VisAst::PubCrate(_) => ExportVis::PubCrate,
            _ => ExportVis::Private,
        };
        let is_open = match it.mods.open_mod {
            OpenAst::None => false,
            _ => true,
        };
        let is_ghost = it.mods.ghost_span.is_some();
        let (is_tactic, is_rule, attr_decl_name) =
            scan_item_attrs(src, arena, it.meta.attrs.start(), it.meta.attrs.len());

        // Register any library attribute name declared via `#[attribute(<name>, ...)]`.
        match attr_decl_name {
            Option::Some(aname) => {
                let item_idx = exports.items.len();
                let def_id = DefId::new(crate_id, *next_def_local);
                *next_def_local += 1u32;
                exports.items.push(ExportedItem {
                    name: aname.clone(),
                    mod_path: String::from_str(mod_path_str),
                    kind: ExportKind::Attribute,
                    def_id,
                    vis,
                    is_open: false,
                    is_ghost: false,
                    is_tactic: false,
                    is_rule: false,
                });
                let _ = exports.crates[cidx].modules[midx].items.insert(aname.clone(), item_idx);
                if export_to_root {
                    let _ = exports.crates[cidx].root_items.insert(aname, item_idx);
                }
            }
            Option::None => {}
        }

        let mut decl_opt: Option<(String, ExportKind)> = Option::None;
        match &it.kind {
            ItemKind::Fn(f) => {
                decl_opt = Option::Some((decl_ident_string(src, f.name), ExportKind::Fn));
            }
            ItemKind::AsmFn(f) => {
                decl_opt = Option::Some((decl_ident_string(src, f.name), ExportKind::AsmFn));
            }
            ItemKind::Law(l) => {
                decl_opt = Option::Some((decl_ident_string(src, l.name), ExportKind::Law));
            }
            ItemKind::Struct(s) => {
                decl_opt = Option::Some((decl_ident_string(src, s.name), ExportKind::Struct));
            }
            ItemKind::Enum(e) => {
                decl_opt = Option::Some((decl_ident_string(src, e.name), ExportKind::Enum));
            }
            ItemKind::TypeAlias(t) => {
                decl_opt = Option::Some((decl_ident_string(src, t.name), ExportKind::TypeAlias));
            }
            ItemKind::Trait(t) => {
                decl_opt = Option::Some((decl_ident_string(src, t.name), ExportKind::Trait));
            }
            ItemKind::Effect(e) => {
                decl_opt = Option::Some((decl_ident_string(src, e.name), ExportKind::Effect));
            }
            ItemKind::EffectAlias(e) => {
                decl_opt = Option::Some((decl_ident_string(src, e.name), ExportKind::EffectAlias));
            }
            ItemKind::Const(c) => {
                decl_opt = Option::Some((decl_ident_string(src, c.name), ExportKind::Const));
            }
            ItemKind::Mod(m) => {
                let mname = decl_ident_string(src, m.name);
                if !mname.is_empty() {
                    let sub_mod_path = if mod_path_str.len() == 0usize {
                        mname.clone()
                    } else {
                        let mut p = String::with_capacity(mod_path_str.len() + 2usize + mname.len());
                        p.push_str(mod_path_str);
                        p.push_str("::");
                        p.push_str(mname.as_str());
                        p
                    };
                    if !exports.crates[cidx].submod_names.contains_key(&sub_mod_path) {
                        let _ = exports.crates[cidx].submod_names.insert(sub_mod_path.clone(), true);
                    }
                    match &m.inline_body {
                        Option::Some(ib) => {
                            index_item_range(
                                exports,
                                cidx,
                                crate_id,
                                next_def_local,
                                file_id,
                                src,
                                arena,
                                sub_mod_path.as_str(),
                                false,
                                ib.items.start(),
                                ib.items.len(),
                            );
                        }
                        Option::None => {}
                    }
                    decl_opt = Option::Some((mname, ExportKind::Module));
                }
            }
            ItemKind::Use(ut) => {
                if vis == ExportVis::Pub || vis == ExportVis::PubCrate {
                    let mut flat: Vec<FlatUseEntry> = Vec::new();
                    let empty_prefix: Vec<String> = Vec::new();
                    flatten_use_tree_rec(src, ut, &empty_prefix, &mut flat);
                    for fi in 0usize..flat.len() {
                        if flat[fi].is_glob {
                            exports.crates[cidx].modules[midx].has_pub_glob = true;
                        } else if !flat[fi].is_underscore && !flat[fi].bound_name.is_empty() {
                            let item_idx = exports.items.len();
                            let def_id = DefId::new(crate_id, *next_def_local);
                            *next_def_local += 1u32;
                            let bname = flat[fi].bound_name.clone();
                            exports.items.push(ExportedItem {
                                name: bname.clone(),
                                mod_path: String::from_str(mod_path_str),
                                kind: ExportKind::ReExport,
                                def_id,
                                vis,
                                is_open: false,
                                is_ghost: false,
                                is_tactic: false,
                                is_rule: false,
                            });
                            let _ = exports.crates[cidx].modules[midx].items.insert(bname.clone(), item_idx);
                            if export_to_root {
                                let _ = exports.crates[cidx].root_items.insert(bname, item_idx);
                            }
                        }
                    }
                }
            }
            _ => {}
        }

        match decl_opt {
            Option::Some((nm, kind)) => {
                if !nm.is_empty() {
                    let item_idx = exports.items.len();
                    let def_id = DefId::new(crate_id, *next_def_local);
                    *next_def_local += 1u32;
                    exports.items.push(ExportedItem {
                        name: nm.clone(),
                        mod_path: String::from_str(mod_path_str),
                        kind,
                        def_id,
                        vis,
                        is_open,
                        is_ghost,
                        is_tactic,
                        is_rule,
                    });
                    let _ = exports.crates[cidx].modules[midx].items.insert(nm.clone(), item_idx);
                    if export_to_root {
                        let _ = exports.crates[cidx].root_items.insert(nm, item_idx);
                    }
                }
            }
            Option::None => {}
        }
    }
}

/// Registers all files and declarations of `krate` into `exports` in O(items) time.
fn index_loaded_crate(exports: &mut ExternCrateIndex, krate: &LoadedCrate) with Alloc + div {
    let cidx = exports.crates.len();
    exports.crates.push(CrateExports {
        crate_name: krate.name.clone(),
        crate_id: krate.crate_id,
        root_dir: krate.root_dir.clone(),
        mod_by_path: HashMap::new(),
        modules: Vec::with_capacity(krate.files.len()),
        root_items: HashMap::new(),
        submod_names: HashMap::new(),
    });
    let _ = exports.crate_by_name.insert(krate.name.clone(), cidx);
    for a in 0usize..krate.aliases.len() {
        let _ = exports.crate_by_name.insert(krate.aliases[a].clone(), cidx);
    }

    let mut next_def_local: u32 = 1u32;
    let has_entry = krate.entry_rel_path.is_some();
    for fi in 0usize..krate.files.len() {
        let lf = &krate.files[fi];
        register_submod_prefixes(&mut exports.crates[cidx], &lf.mod_path);
        // Export items directly to crate root when this file is the explicit entry file (`files[0]`)
        // OR when a single-segment file has the same stem as the crate name/alias (e.g. `<c>/<c>.tl`).
        let mut export_to_root = has_entry && fi == 0usize;
        if !export_to_root && lf.mod_path.len() == 1usize {
            let stem = lf.mod_path[0usize].as_str();
            if stem == krate.name.as_str() {
                export_to_root = true;
            } else {
                for a in 0usize..krate.aliases.len() {
                    if stem == krate.aliases[a].as_str() {
                        export_to_root = true;
                        break;
                    }
                }
            }
        }
        index_item_range(
            exports,
            cidx,
            krate.crate_id,
            &mut next_def_local,
            lf.file_id,
            lf.source.as_str(),
            &krate.arena,
            lf.mod_path_str.as_str(),
            export_to_root,
            lf.ast.items.start(),
            lf.ast.items.len(),
        );
    }
}

// ---- Recursive Workspace Loader (`load_workspace`) --------------------------------------------------

/// Intermediate topological node discovered before file parsing.
struct CratePlanNode {
    pub root_dir: String,
    pub canonical_name: String,
    pub aliases: Vec<String>,
    pub manifest: Option<Manifest>,
    pub dep_names: Vec<String>,
    pub dep_dirs: Vec<String>,
    pub is_root: bool,
    /// The crate is this file alone: `root_dir` is not searched.
    only_file: Option<String>,
}

impl Drop for CratePlanNode {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CratePlanNode {
            root_dir,
            canonical_name,
            aliases,
            manifest,
            dep_names,
            dep_dirs,
            is_root: _,
            only_file,
        } = self;
        let _ = (root_dir, canonical_name, aliases, manifest, dep_names, dep_dirs, only_file);
    }
}

fn push_unique_alias(aliases: &mut Vec<String>, name: &str) with Alloc {
    if name.len() == 0usize {
        return;
    }
    for i in 0usize..aliases.len() {
        if aliases[i].as_str() == name {
            return;
        }
    }
    aliases.push(String::from_str(name));
}

/// DFS topological discovery of crate dependencies rooted at `root_dir`.
/// `state`: `1` = visiting (cycle), `2` = visited & emitted into `topo`.
fn visit_crate_dfs(
    root_dir: &str,
    alias_name: &str,
    known_manifest: Option<Manifest>,
    is_root: bool,
    state: &mut HashMap<String, u8>,
    dir_to_plan: &mut HashMap<String, usize>,
    topo: &mut Vec<CratePlanNode>,
) -> Result<(), String> with World + Alloc + div {
    let norm_dir = path_normalize(root_dir);
    match state.get(&norm_dir) {
        Option::Some(st_ref) => {
            let st = *st_ref;
            if st == 1u8 {
                let mut msg = String::from_str("cyclic crate dependency involving ");
                msg.push_str(norm_dir.as_str());
                return Result::Err(msg);
            }
            if st == 2u8 {
                // Already scheduled; record additional alias if imported under another name.
                match dir_to_plan.get(&norm_dir) {
                    Option::Some(idx_ref) => {
                        let idx = *idx_ref;
                        push_unique_alias(&mut topo[idx].aliases, alias_name);
                    }
                    Option::None => {}
                }
                return Result::Ok(());
            }
        }
        Option::None => {}
    }

    let _ = state.insert(norm_dir.clone(), 1u8);

    let manifest_opt: Option<Manifest> = match known_manifest {
        Option::Some(m) => Option::Some(m),
        Option::None => {
            let nested_toml = path_join(norm_dir.as_str(), "tl.toml");
            if fs_exists(nested_toml.as_str()) {
                let txt = match read_to_string(nested_toml.as_str()) {
                    Result::Ok(s) => s,
                    Result::Err(_) => {
                        let mut msg = String::from_str("failed to read dependency manifest: ");
                        msg.push_str(nested_toml.as_str());
                        return Result::Err(msg);
                    }
                };
                let parsed = parse_manifest(txt.as_str(), nested_toml.as_str())?;
                Option::Some(parsed)
            } else {
                Option::None
            }
        }
    };

    let mut dep_names: Vec<String> = Vec::new();
    let mut dep_dirs: Vec<String> = Vec::new();
    match &manifest_opt {
        Option::Some(m) => {
            for di in 0usize..m.dependencies.len() {
                let dep_name = m.dependencies[di].name.clone();
                let dep_dir = path_normalize(
                    path_join(norm_dir.as_str(), m.dependencies[di].path.as_str()).as_str(),
                );
                dep_names.push(dep_name.clone());
                dep_dirs.push(dep_dir.clone());
                visit_crate_dfs(
                    dep_dir.as_str(),
                    dep_name.as_str(),
                    Option::None,
                    false,
                    state,
                    dir_to_plan,
                    topo,
                )?;
            }
        }
        Option::None => {}
    }

    let dir_base = path_basename(norm_dir.as_str());
    let canonical_name = match &manifest_opt {
        Option::Some(m) => m.package.name.clone(),
        Option::None => {
            if alias_name.len() > 0usize {
                String::from_str(alias_name)
            } else {
                dir_base.clone()
            }
        }
    };
    let mut aliases: Vec<String> = Vec::with_capacity(3usize);
    push_unique_alias(&mut aliases, canonical_name.as_str());
    push_unique_alias(&mut aliases, alias_name);
    push_unique_alias(&mut aliases, dir_base.as_str());

    let plan_idx = topo.len();
    topo.push(CratePlanNode {
        root_dir: norm_dir.clone(),
        canonical_name,
        aliases,
        manifest: manifest_opt,
        dep_names,
        dep_dirs,
        is_root,
        only_file: Option::None,
    });
    let _ = dir_to_plan.insert(norm_dir.clone(), plan_idx);
    let _ = state.insert(norm_dir, 2u8);
    Result::Ok(())
}

/// Assigns the canonical `CrateId` for a discovered crate node:
/// - `lang` -> `CrateId::LANG` (`1`)
/// - `door` -> `CrateId::DOOR` (`2`)
/// - root crate (when neither `lang` nor `door`) -> `CrateId::LOCAL` (`0`)
/// - all other dependency crates -> sequential IDs starting at `3u32`.
fn assign_crate_id(node: &CratePlanNode, next_dep_cid: &mut u32) -> CrateId with Alloc {
    let dir_base = path_basename(node.root_dir.as_str());
    if node.canonical_name.as_str() == "lang" || dir_base.as_str() == "lang" {
        return CrateId::LANG;
    }
    if node.canonical_name.as_str() == "door" || dir_base.as_str() == "door" {
        return CrateId::DOOR;
    }
    if node.is_root {
        return CrateId::LOCAL;
    }
    let cid = CrateId(*next_dep_cid);
    *next_dep_cid += 1u32;
    cid
}

/// Loads and parses all `.tl` files for one `CratePlanNode`.
fn load_single_crate(
    crate_id: CrateId,
    node: CratePlanNode,
    loaded_crates: &[LoadedCrate],
    dir_to_crate: &HashMap<String, usize>,
    next_file_id: &mut u32,
) -> Result<LoadedCrate, String> with World + Alloc + div {
    let CratePlanNode {
        root_dir,
        canonical_name,
        aliases,
        manifest,
        dep_names,
        dep_dirs,
        is_root,
        only_file,
    } = node;

    let mut dep_crate_ids: Vec<CrateId> = Vec::with_capacity(dep_dirs.len());
    for i in 0usize..dep_dirs.len() {
        match dir_to_crate.get(&dep_dirs[i]) {
            Option::Some(cidx_ref) => {
                let cidx = *cidx_ref;
                if cidx < loaded_crates.len() {
                    dep_crate_ids.push(loaded_crates[cidx].crate_id);
                }
            }
            Option::None => {}
        }
    }

    let entry_rel_opt: Option<String> = match &manifest {
        Option::Some(m) => match &m.package.entry {
            Option::Some(e) => Option::Some(path_normalize(e.as_str())),
            Option::None => Option::None,
        },
        Option::None => Option::None,
    };

    let mut arena = AstArena::new();
    let mut files: Vec<LoadedFile> = Vec::new();
    let mut loaded_rel: HashMap<String, bool> = HashMap::new();
    if let Option::Some(path) = &only_file {
        let fid = FileId::from_raw(*next_file_id);
        *next_file_id += 1u32;
        let name = path_basename(path.as_str());
        files.push(load_and_parse_one_file(fid, path.as_str(), name.as_str(), &mut arena)?);
    }

    // 1. If the crate specifies an explicit `entry`, load it as `files[0]` and its declared `mod`
    //    children immediately after in declaration order.
    match &entry_rel_opt {
        Option::Some(entry_rel) => {
            let entry_abs = path_normalize(path_join(root_dir.as_str(), entry_rel.as_str()).as_str());
            let fid = FileId::from_raw(*next_file_id);
            *next_file_id += 1u32;
            let entry_lf =
                load_and_parse_one_file(fid, entry_abs.as_str(), entry_rel.as_str(), &mut arena)?;
            let _ = loaded_rel.insert(entry_rel.clone(), true);
            files.push(entry_lf);
            load_explicit_mod_children(
                root_dir.as_str(),
                0usize,
                true,
                &mut files,
                &mut arena,
                &mut loaded_rel,
                next_file_id,
            )?;
        }
        Option::None => {}
    }

    // 2. Recursively discover all remaining `.tl` files in the crate root directory in sorted order.
    let mut discovered: Vec<String> = Vec::new();
    if only_file.is_none() {
        discover_tl_files_rec(root_dir.as_str(), "", &mut discovered)?;
    }
    if files.capacity() < files.len() + discovered.len() {
        files.reserve(discovered.len());
    }
    for i in 0usize..discovered.len() {
        let rel_norm = path_normalize(discovered[i].as_str());
        if loaded_rel.contains_key(&rel_norm) {
            continue;
        }
        let abs_path = path_normalize(path_join(root_dir.as_str(), rel_norm.as_str()).as_str());
        let fid = FileId::from_raw(*next_file_id);
        *next_file_id += 1u32;
        let lf = load_and_parse_one_file(fid, abs_path.as_str(), rel_norm.as_str(), &mut arena)?;
        let _ = loaded_rel.insert(rel_norm, true);
        files.push(lf);
    }

    let mut total_lines: usize = 0usize;
    let mut total_bytes: usize = 0usize;
    let mut lex_errors: usize = 0usize;
    let mut parse_errors: usize = 0usize;
    for fi in 0usize..files.len() {
        total_lines += files[fi].line_count;
        total_bytes += files[fi].source.len();
        lex_errors += files[fi].lex_errors;
        parse_errors += files[fi].parse_errors;
    }

    Result::Ok(LoadedCrate {
        crate_id,
        name: canonical_name,
        aliases,
        root_dir,
        manifest,
        dep_names,
        dep_crate_ids,
        is_root,
        entry_rel_path: entry_rel_opt,
        files,
        arena,
        total_lines,
        total_bytes,
        lex_errors,
        parse_errors,
    })
}

fn now_ns() -> u64 with World {
    match monotonic_ns() {
        Result::Ok(ns) => ns,
        Result::Err(_) => 0u64,
    }
}

/// Recursively loads a Tactile workspace rooted at `manifest_path` (`tl.toml`), parsing every
/// crate and module into shared `AstArena`s and populating the O(1) `ExternCrateIndex`.
pub fn load_workspace(manifest_path: &str) -> Result<LoadedWorkspace, String> with World + Alloc + div {
    let t0 = now_ns();
    let norm_manifest = path_normalize(manifest_path);
    let manifest_src = match read_to_string(norm_manifest.as_str()) {
        Result::Ok(s) => s,
        Result::Err(_) => {
            let mut msg = String::from_str("failed to read workspace manifest: ");
            msg.push_str(norm_manifest.as_str());
            return Result::Err(msg);
        }
    };
    let root_manifest_copy = parse_manifest(manifest_src.as_str(), norm_manifest.as_str())?;
    let root_manifest_for_node = parse_manifest(manifest_src.as_str(), norm_manifest.as_str())?;
    let root_dir = root_manifest_copy.root_dir.clone();
    let root_pkg_name = root_manifest_copy.package.name.clone();

    let mut state: HashMap<String, u8> = HashMap::new();
    let mut dir_to_plan: HashMap<String, usize> = HashMap::new();
    let mut topo: Vec<CratePlanNode> = Vec::new();
    visit_crate_dfs(
        root_dir.as_str(),
        root_pkg_name.as_str(),
        Option::Some(root_manifest_for_node),
        true,
        &mut state,
        &mut dir_to_plan,
        &mut topo,
    )?;
    load_planned_crates(topo, root_manifest_copy, t0)
}

/// The standalone unit `file_path` as a workspace: the root crate is that one file, and it depends
/// on the `lang` and `std` of `lib_root`.
pub fn load_standalone_workspace(file_path: &str, lib_root: &str) -> Result<LoadedWorkspace, String>
    with World + Alloc + div
{
    let t0 = now_ns();
    let unit = path_normalize(file_path);
    let manifest_path = path_join(path_dirname(unit.as_str()).as_str(), "tl.toml");
    let manifest = parse_manifest("[package]\nname = \"unit\"\n", manifest_path.as_str())?;
    let mut state: HashMap<String, u8> = HashMap::new();
    let mut dir_to_plan: HashMap<String, usize> = HashMap::new();
    let mut topo: Vec<CratePlanNode> = Vec::new();
    let mut dep_names: Vec<String> = Vec::with_capacity(2usize);
    let mut dep_dirs: Vec<String> = Vec::with_capacity(2usize);
    for li in 0usize..2usize {
        let name = if li == 0usize { "lang" } else { "std" };
        let dir = path_normalize(path_join(lib_root, name).as_str());
        visit_crate_dfs(dir.as_str(), name, Option::None, false, &mut state, &mut dir_to_plan, &mut topo)?;
        dep_names.push(String::from_str(name));
        dep_dirs.push(dir);
    }
    let mut aliases: Vec<String> = Vec::with_capacity(1usize);
    aliases.push(String::from_str("unit"));
    topo.push(CratePlanNode {
        root_dir: unit.clone(),
        canonical_name: String::from_str("unit"),
        aliases,
        manifest: Option::None,
        dep_names,
        dep_dirs,
        is_root: true,
        only_file: Option::Some(unit),
    });
    load_planned_crates(topo, manifest, t0)
}

/// Loads the crates of `topo`, which lists dependencies before the crates that use them.
fn load_planned_crates(
    mut topo: Vec<CratePlanNode>,
    root_manifest_copy: Manifest,
    t0: u64,
) -> Result<LoadedWorkspace, String> with World + Alloc + div {
    let crate_count = topo.len();
    let mut crates: Vec<LoadedCrate> = Vec::with_capacity(crate_count);
    let mut dir_to_crate: HashMap<String, usize> = HashMap::with_capacity(crate_count * 2usize);
    let mut exports = ExternCrateIndex::new();
    let mut next_file_id: u32 = 0u32;
    let mut total_files: usize = 0usize;
    let mut total_lines: usize = 0usize;
    let mut total_bytes: usize = 0usize;
    let mut total_lex_errors: usize = 0usize;
    let mut total_parse_errors: usize = 0usize;
    let mut root_crate_idx: usize = 0usize;

    // Drain `topo` in order (dependencies first, root last).
    let mut rev_nodes: Vec<CratePlanNode> = Vec::with_capacity(crate_count);
    while let Option::Some(n) = topo.pop() {
        rev_nodes.push(n);
    }
    let mut next_dep_cid: u32 = 3u32;
    while let Option::Some(node) = rev_nodes.pop() {
        let idx = crates.len();
        let is_root = node.is_root;
        let crate_id = assign_crate_id(&node, &mut next_dep_cid);
        let krate = load_single_crate(
            crate_id,
            node,
            crates.as_slice(),
            &dir_to_crate,
            &mut next_file_id,
        )?;
        total_files += krate.files.len();
        total_lines += krate.total_lines;
        total_bytes += krate.total_bytes;
        total_lex_errors += krate.lex_errors;
        total_parse_errors += krate.parse_errors;
        let _ = dir_to_crate.insert(krate.root_dir.clone(), idx);
        index_loaded_crate(&mut exports, &krate);
        if is_root {
            root_crate_idx = idx;
        }
        crates.push(krate);
    }

    let load_us = now_ns().saturating_sub(t0) / 1000u64;
    Result::Ok(LoadedWorkspace {
        root_manifest: root_manifest_copy,
        root_crate_idx,
        crates,
        dir_to_crate,
        exports,
        total_files,
        total_lines,
        total_bytes,
        total_lex_errors,
        total_parse_errors,
        load_us,
    })
}

// ---- Cross-Reference Validation (`validate_workspace_cross_refs`) -----------------------------------

/// Summary returned by `validate_workspace_cross_refs`.
pub struct WorkspaceCheckSummary {
    pub ok: bool,
    pub crates_checked: usize,
    pub files_checked: usize,
    pub items_indexed: usize,
    pub tactics_crates_ok: usize,
    pub tactics_crates_missing: Vec<String>,
    pub default_tactic_ok: bool,
    pub pipeline_passes_checked: usize,
    pub pipeline_passes_missing: Vec<String>,
    pub use_imports_checked: usize,
    pub use_imports_resolved: usize,
    pub use_imports_unresolved: usize,
    pub use_imports_unloaded_dep: usize,
    pub diagnostics: Vec<String>,
}

impl Drop for WorkspaceCheckSummary {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let WorkspaceCheckSummary {
            ok: _,
            crates_checked: _,
            files_checked: _,
            items_indexed: _,
            tactics_crates_ok: _,
            tactics_crates_missing,
            default_tactic_ok: _,
            pipeline_passes_checked: _,
            pipeline_passes_missing,
            use_imports_checked: _,
            use_imports_resolved: _,
            use_imports_unresolved: _,
            use_imports_unloaded_dep: _,
            diagnostics,
        } = self;
        let _ = (tactics_crates_missing, pipeline_passes_missing, diagnostics);
    }
}

/// Joins segments `segs[lo..hi]` with `"::"`.
fn join_segs(segs: &Vec<String>, lo: usize, hi: usize) -> String with Alloc {
    let mut out = String::new();
    for i in lo..hi {
        if i > lo {
            out.push_str("::");
        }
        out.push_str(segs[i].as_str());
    }
    out
}

fn copy_segs(segs: &Vec<String>) -> Vec<String> with Alloc {
    let mut out: Vec<String> = Vec::with_capacity(segs.len() + 1usize);
    for i in 0usize..segs.len() {
        out.push(segs[i].clone());
    }
    out
}

/// Appends every `use` of `items`, inline modules included, to `out`, and the module path each is
/// written in to `sites`.
fn collect_uses(
    src: &str,
    ast: &AstArena,
    items: std::alloc::arena::IdRange<Item>,
    site: &Vec<String>,
    sites: &mut Vec<Vec<String>>,
    out: &mut Vec<FlatUseEntry>,
    depth: u32,
) with Alloc + div
    decreases depth
{
    if depth == 0u32 {
        return;
    }
    let empty_base: Vec<String> = Vec::new();
    for ii in 0u32..items.len() {
        let Option::Some(it) = ast.items.get(items.at(ii)) else { continue; };
        match &it.kind {
            ItemKind::Use(ut) => {
                flatten_use_tree_rec(src, ut, &empty_base, out);
                while sites.len() < out.len()
                    decreases out.len() - sites.len()
                {
                    sites.push(copy_segs(site));
                }
            }
            ItemKind::Mod(m) => {
                if let Option::Some(ib) = &m.inline_body {
                    let mut inner = copy_segs(site);
                    inner.push(decl_ident_string(src, m.name));
                    collect_uses(src, ast, ib.items, &inner, sites, out, depth - 1u32);
                }
            }
            _ => {}
        }
    }
}

/// The key of a name bound in a module.
fn use_key(module: &Vec<String>, name: &str) -> String with Alloc {
    let mut key = join_segs(module, 0usize, module.len());
    key.push('|');
    key.push_str(name);
    key
}

/// Whether `segs[start..]` under `base` names something its module imports, even privately, so a
/// module inside it may import it again. `own` is the key of the importing `use` itself.
fn imports_it(bound: &HashMap<String, bool>, own: &str, base: &Vec<String>, segs: &Vec<String>, start: usize) -> bool with Alloc {
    if segs.len() <= start {
        return false;
    }
    let mut module = copy_segs(base);
    for i in start..(segs.len() - 1usize) {
        module.push(segs[i].clone());
    }
    let key = use_key(&module, segs[segs.len() - 1usize].as_str());
    (key.as_str() != own && bound.contains_key(&key)) || bound.contains_key(&use_key(&module, "*"))
}

/// Resolves relative path `segs[start..]` inside `crate_idx` (optionally prefixed by `base_mod`),
/// returning `true` if it resolves to an exported item, module, enum variant/member, or pub-glob module.
fn resolve_in_crate(
    exports: &ExternCrateIndex,
    crate_idx: usize,
    base_mod: &Vec<String>,
    segs: &Vec<String>,
    start: usize,
    is_glob: bool,
) -> bool with Alloc {
    if crate_idx >= exports.crates.len() {
        return false;
    }
    let total_len = base_mod.len() + (segs.len() - start);
    if total_len == 0usize {
        return true;
    }
    let mut full: Vec<String> = Vec::with_capacity(total_len);
    for i in 0usize..base_mod.len() {
        full.push(base_mod[i].clone());
    }
    for i in start..segs.len() {
        full.push(segs[i].clone());
    }

    let ce = &exports.crates[crate_idx];
    let full_str = join_segs(&full, 0usize, full.len());

    // 1. Glob import `use a::b::*;`: target must be a module or an enum/trait/struct type.
    if is_glob {
        if ce.mod_by_path.contains_key(&full_str) || ce.submod_names.contains_key(&full_str) {
            return true;
        }
        if full.len() >= 2usize {
            let parent = join_segs(&full, 0usize, full.len() - 1usize);
            let leaf = full[full.len() - 1usize].as_str();
            if exports.lookup_item_in_crate(crate_idx, parent.as_str(), leaf).is_some() {
                return true;
            }
        } else if full.len() == 1usize {
            if exports.lookup_item_in_crate(crate_idx, "", full[0usize].as_str()).is_some() {
                return true;
            }
        }
        return false;
    }

    // 2. Direct module import `use dep::a::b;`.
    if ce.mod_by_path.contains_key(&full_str) || ce.submod_names.contains_key(&full_str) {
        return true;
    }

    // 3. Crate-root item `use dep::Item;` (from entry file or `<crate>/<crate>.tl`).
    if full.len() == 1usize {
        if exports.lookup_item_in_crate(crate_idx, "", full[0usize].as_str()).is_some() {
            return true;
        }
        return false;
    }

    // 4. Module item `use dep::m1::m2::Item;`.
    let mod_str = join_segs(&full, 0usize, full.len() - 1usize);
    let item_name = full[full.len() - 1usize].as_str();
    if exports.lookup_item_in_crate(crate_idx, mod_str.as_str(), item_name).is_some() {
        return true;
    }

    // 5. Module carries `pub use ...::*;` wildcard re-export.
    match ce.mod_by_path.get(&mod_str) {
        Option::Some(midx_ref) => {
            if ce.modules[*midx_ref].has_pub_glob {
                return true;
            }
        }
        Option::None => {}
    }

    // A module's missing item is not an item of whatever shares the module's name.
    if ce.mod_by_path.contains_key(&mod_str) || ce.submod_names.contains_key(&mod_str) {
        return false;
    }

    // 6. Enum variant or associated item `use dep::m::Type::Variant;`.
    if full.len() >= 3usize {
        let gp_mod = join_segs(&full, 0usize, full.len() - 2usize);
        let type_name = full[full.len() - 2usize].as_str();
        if exports.lookup_item_in_crate(crate_idx, gp_mod.as_str(), type_name).is_some() {
            return true;
        }
    } else if full.len() == 2usize {
        if exports.lookup_item_in_crate(crate_idx, "", full[0usize].as_str()).is_some() {
            return true;
        }
    }

    false
}

/// Validates a `[pipeline]` pass path against `ws.exports`.
fn check_pipeline_pass(
    ws: &LoadedWorkspace,
    path: &str,
    checked: &mut usize,
    missing: &mut Vec<String>,
    diags: &mut Vec<String>,
) with Alloc {
    *checked += 1usize;
    if ws.exports.lookup_full_path(path).is_none() {
        missing.push(String::from_str(path));
        let mut msg = String::from_str("unresolved `[pipeline]` pass item: ");
        msg.push_str(path);
        diags.push(msg);
    }
}

/// Validates `[proof] tactics`, `[proof] default`, `[pipeline]` pass item paths, and `use`
/// imports across all loaded crates and modules in `ws` using O(1) `ExternCrateIndex` lookups.
pub fn validate_workspace_cross_refs(ws: &LoadedWorkspace) -> WorkspaceCheckSummary with Alloc + div {
    let mut tactics_crates_ok: usize = 0usize;
    let mut tactics_crates_missing: Vec<String> = Vec::new();
    let mut default_tactic_ok = true;
    let mut pipeline_passes_checked: usize = 0usize;
    let mut pipeline_passes_missing: Vec<String> = Vec::new();
    let mut use_imports_checked: usize = 0usize;
    let mut use_imports_resolved: usize = 0usize;
    let mut use_imports_unresolved: usize = 0usize;
    let mut use_imports_unloaded_dep: usize = 0usize;
    let mut diagnostics: Vec<String> = Vec::new();

    // 1. Validate `[proof] tactics` crates exist.
    let tac_list = &ws.root_manifest.proof.tactics;
    for i in 0usize..tac_list.len() {
        let tname = tac_list[i].as_str();
        if ws.exports.has_crate(tname) {
            tactics_crates_ok += 1usize;
        } else {
            tactics_crates_missing.push(String::from_str(tname));
            let mut msg = String::from_str("unresolved `[proof] tactics` crate: ");
            msg.push_str(tname);
            diagnostics.push(msg);
        }
    }

    // 2. Validate `[proof] default` resolves to an item or module in a loaded crate.
    match &ws.root_manifest.proof.default_tactic {
        Option::Some(def_tac) => {
            let mut found = ws.exports.lookup_full_path(def_tac.as_str()).is_some();
            if !found {
                // Also accept `crate::mod` where module `mod` defines a tactic item.
                let bs = def_tac.as_bytes();
                let mut sep_opt: Option<usize> = Option::None;
                let mut idx: usize = 0usize;
                while idx + 1usize < bs.len() {
                    if bs[idx] == b':' && bs[idx + 1usize] == b':' {
                        sep_opt = Option::Some(idx);
                        break;
                    }
                    idx += 1usize;
                }
                match sep_opt {
                    Option::Some(sep) => {
                        let cname = slice_to_string(bs, 0usize, sep);
                        let mpath = slice_to_string(bs, sep + 2usize, bs.len());
                        if ws.exports.has_module(cname.as_str(), mpath.as_str()) {
                            found = true;
                        }
                    }
                    Option::None => {}
                }
            }
            if !found {
                default_tactic_ok = false;
                let mut msg = String::from_str("unresolved `[proof] default` tactic: ");
                msg.push_str(def_tac.as_str());
                diagnostics.push(msg);
            }
        }
        Option::None => {}
    }

    // 3. Validate all `[pipeline]` pass item paths resolve in loaded crates.
    let pipe = &ws.root_manifest.pipeline;
    for i in 0usize..pipe.mir.len() {
        check_pipeline_pass(
            ws,
            pipe.mir[i].as_str(),
            &mut pipeline_passes_checked,
            &mut pipeline_passes_missing,
            &mut diagnostics,
        );
    }
    for i in 0usize..pipe.a64.len() {
        check_pipeline_pass(
            ws,
            pipe.a64[i].as_str(),
            &mut pipeline_passes_checked,
            &mut pipeline_passes_missing,
            &mut diagnostics,
        );
    }
    match &pipe.a64_emitter {
        Option::Some(em) => check_pipeline_pass(
            ws,
            em.as_str(),
            &mut pipeline_passes_checked,
            &mut pipeline_passes_missing,
            &mut diagnostics,
        ),
        Option::None => {}
    }
    for i in 0usize..pipe.x64.len() {
        check_pipeline_pass(
            ws,
            pipe.x64[i].as_str(),
            &mut pipeline_passes_checked,
            &mut pipeline_passes_missing,
            &mut diagnostics,
        );
    }
    match &pipe.x64_emitter {
        Option::Some(em) => check_pipeline_pass(
            ws,
            em.as_str(),
            &mut pipeline_passes_checked,
            &mut pipeline_passes_missing,
            &mut diagnostics,
        ),
        Option::None => {}
    }
    for i in 0usize..pipe.post_ra.len() {
        check_pipeline_pass(
            ws,
            pipe.post_ra[i].as_str(),
            &mut pipeline_passes_checked,
            &mut pipeline_passes_missing,
            &mut diagnostics,
        );
    }
    match &pipe.on_uncertified {
        Option::Some(policy) => {
            let ps = policy.as_str();
            if ps != "drop-pass" && ps != "fail" {
                let mut msg = String::from_str(
                    "invalid `[pipeline] on_uncertified` value (expected \"drop-pass\" or \"fail\"): ",
                );
                msg.push_str(ps);
                diagnostics.push(msg);
            }
        }
        Option::None => {}
    }

    // 4. Validate `use dep::...` / `use crate::...` imports across all loaded crates and modules,
    //    inline modules included.
    let empty_base: Vec<String> = Vec::new();
    for cidx in 0usize..ws.crates.len() {
        let krate = &ws.crates[cidx];
        let mut sites: Vec<Vec<String>> = Vec::new();
        let mut uses: Vec<FlatUseEntry> = Vec::new();
        let mut files: Vec<usize> = Vec::new();
        for fi in 0usize..krate.files.len() {
            let lf = &krate.files[fi];
            collect_uses(lf.source.as_str(), &krate.arena, lf.ast.items, &lf.mod_path, &mut sites, &mut uses, 32u32);
            while files.len() < uses.len()
                decreases uses.len() - files.len()
            {
                files.push(fi);
            }
        }
        // What each module imports, which the modules inside it may import again.
        let mut bound: HashMap<String, bool> = HashMap::new();
        for ui in 0usize..uses.len() {
            if !uses[ui].is_underscore {
                let name = if uses[ui].is_glob { "*" } else { uses[ui].bound_name.as_str() };
                let _ = bound.insert(use_key(&sites[ui], name), true);
            }
        }
        for ui in 0usize..uses.len() {
            let entry = &uses[ui];
            if entry.segs.len() == 0usize {
                continue;
            }
            let lf = &krate.files[files[ui]];
            let site = &sites[ui];
            let inline = site.len() > lf.mod_path.len();
            let mut parent_mod: Vec<String> = Vec::new();
            for p in 1usize..site.len() {
                parent_mod.push(site[p - 1usize].clone());
            }
            let own = use_key(site, entry.bound_name.as_str());
            use_imports_checked += 1usize;
            let head = entry.segs[0usize].as_str();
            let mut what = "unresolved import in ";
            let ok = if head == "crate" {
                resolve_in_crate(&ws.exports, cidx, &empty_base, &entry.segs, 1usize, entry.is_glob)
                    || imports_it(&bound, own.as_str(), &empty_base, &entry.segs, 1usize)
                    || (parent_mod.len() > 0usize
                        && (resolve_in_crate(&ws.exports, cidx, &parent_mod, &entry.segs, 1usize, entry.is_glob)
                            || imports_it(&bound, own.as_str(), &parent_mod, &entry.segs, 1usize)))
            } else if head == "self" {
                resolve_in_crate(&ws.exports, cidx, site, &entry.segs, 1usize, entry.is_glob)
                    || imports_it(&bound, own.as_str(), site, &entry.segs, 1usize)
            } else if head == "super" {
                resolve_in_crate(&ws.exports, cidx, &parent_mod, &entry.segs, 1usize, entry.is_glob)
                    || imports_it(&bound, own.as_str(), &parent_mod, &entry.segs, 1usize)
            } else {
                let ckey = String::from_str(head);
                match ws.exports.crate_by_name.get(&ckey) {
                    Option::Some(target_cidx_ref) => {
                        what = "unresolved cross-crate import in ";
                        resolve_in_crate(&ws.exports, *target_cidx_ref, &empty_base, &entry.segs, 1usize, entry.is_glob)
                    }
                    Option::None => {
                        // A sibling `mod foo;` (`use foo::Bar;`), or, in an inline module, a path
                        // from that module or through one of its imports.
                        what = "unknown crate in import at ";
                        let local = resolve_in_crate(&ws.exports, cidx, &empty_base, &entry.segs, 0usize, entry.is_glob)
                            || (inline
                                && (resolve_in_crate(&ws.exports, cidx, site, &entry.segs, 0usize, entry.is_glob)
                                    || (head != entry.bound_name.as_str() && bound.contains_key(&use_key(site, head)))));
                        if !local && !krate.is_root {
                            // Non-root dependency crate without its own `tl.toml` referencing
                            // a transitive crate not listed in the root manifest.
                            use_imports_unloaded_dep += 1usize;
                            continue;
                        }
                        local
                    }
                }
            };
            if ok {
                use_imports_resolved += 1usize;
            } else {
                use_imports_unresolved += 1usize;
                if diagnostics.len() < 64usize {
                    let mut msg = String::from_str(what);
                    msg.push_str(lf.path.as_str());
                    msg.push_str(": ");
                    let pstr = join_segs(&entry.segs, 0usize, entry.segs.len());
                    msg.push_str(pstr.as_str());
                    diagnostics.push(msg);
                }
            }
        }
    }

    let ok = tactics_crates_missing.is_empty()
        && default_tactic_ok
        && pipeline_passes_missing.is_empty()
        && use_imports_unresolved == 0usize;

    WorkspaceCheckSummary {
        ok,
        crates_checked: ws.crates.len(),
        files_checked: ws.total_files,
        items_indexed: ws.exports.item_count(),
        tactics_crates_ok,
        tactics_crates_missing,
        default_tactic_ok,
        pipeline_passes_checked,
        pipeline_passes_missing,
        use_imports_checked,
        use_imports_resolved,
        use_imports_unresolved,
        use_imports_unloaded_dep,
        diagnostics,
    }
}

// ---- Library Imports Of A Standalone Unit -----------------------------------------------------------

/// Appends to `out` the `use` paths of `items` into `lang` or `std`.
fn collect_library_uses(
    src: &str,
    ast: &AstArena,
    items: std::alloc::arena::IdRange<Item>,
    out: &mut Vec<FlatUseEntry>,
    depth: u32,
) with Alloc + div
    decreases depth
{
    if depth == 0u32 {
        return;
    }
    let empty_base: Vec<String> = Vec::new();
    for ii in 0u32..items.len() {
        let Option::Some(it) = ast.items.get(items.at(ii)) else { continue; };
        match &it.kind {
            ItemKind::Use(ut) => {
                let mut flat: Vec<FlatUseEntry> = Vec::new();
                flatten_use_tree_rec(src, ut, &empty_base, &mut flat);
                while let Option::Some(entry) = flat.pop() {
                    if entry.segs.len() > 0usize && (entry.segs[0usize].as_str() == "lang" || entry.segs[0usize].as_str() == "std") {
                        out.push(entry);
                    }
                }
            }
            ItemKind::Mod(m) => {
                if let Option::Some(ib) = &m.inline_body {
                    collect_library_uses(src, ast, ib.items, out, depth - 1u32);
                }
            }
            _ => {}
        }
    }
}

/// The `use` paths of a standalone unit into the `lang` and `std` of `root_dir` that name nothing
/// there.  A workspace checks these in `validate_workspace_cross_refs`; a standalone unit is
/// checked without the libraries, so their imports are looked up here.
pub fn unresolved_library_imports(
    root_dir: Option<&str>,
    src: &str,
    ast: &AstArena,
    file: &AstFile,
) -> Result<Vec<String>, String> with World + Alloc + div {
    let mut uses: Vec<FlatUseEntry> = Vec::new();
    collect_library_uses(src, ast, file.items, &mut uses, 32u32);
    let mut missing: Vec<String> = Vec::new();
    if uses.len() == 0usize {
        return Result::Ok(missing);
    }
    let Option::Some(root) = root_dir else {
        return Result::Err(String::from_str("cannot find the library sources to check the imports"));
    };
    let mut exports = ExternCrateIndex::new();
    let mut crates: Vec<LoadedCrate> = Vec::with_capacity(2usize);
    let dir_to_crate: HashMap<String, usize> = HashMap::new();
    let mut next_file_id: u32 = 1u32;
    for li in 0usize..2usize {
        let name = if li == 0usize { "lang" } else { "std" };
        let node = CratePlanNode {
            root_dir: path_join(root, name),
            canonical_name: String::from_str(name),
            aliases: Vec::new(),
            manifest: Option::None,
            dep_names: Vec::new(),
            dep_dirs: Vec::new(),
            is_root: false,
            only_file: Option::None,
        };
        let cid = if li == 0usize { CrateId::LANG } else { CrateId(3u32) };
        let krate = load_single_crate(cid, node, crates.as_slice(), &dir_to_crate, &mut next_file_id)?;
        index_loaded_crate(&mut exports, &krate);
        crates.push(krate);
    }
    let empty_base: Vec<String> = Vec::new();
    for ui in 0usize..uses.len() {
        let entry = &uses[ui];
        let hkey = String::from_str(entry.segs[0usize].as_str());
        let ok = match exports.crate_by_name.get(&hkey) {
            Option::Some(cidx) => resolve_in_crate(&exports, *cidx, &empty_base, &entry.segs, 1usize, entry.is_glob),
            Option::None => false,
        };
        if !ok {
            missing.push(join_segs(&entry.segs, 0usize, entry.segs.len()));
        }
    }
    Result::Ok(missing)
}
