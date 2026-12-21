//! Diagnostics of failed proofs: the source line, the failing goal, and the lemma calls that added
//! nothing, with the reason. Nothing here is read by the prover: the printer only reads the term
//! arena, and the ledger only reaches the error that is printed, so what is accepted or refused
//! does not depend on it.

use lang::bool::bool;
use lang::drop::Drop;
use lang::int::{u8, u32, u64, usize};
use lang::result::Result;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::str::from_utf8;
use term::arena::{FVarId, NatLitData, TermArena, TermId, TermNode};
use term::names::{NameComponent, NameId};

/// An unknown source position.
pub const NO_OFFSET: u32 = 4294967295u32;

/// Notes kept in all and per function, and notes printed with one failure.
const MAX_NOTES: usize = 4096usize;
const MAX_OWN_NOTES: usize = 32usize;
const MAX_PRINTED: usize = 16usize;
/// A printed term keeps this much of its start and of its end.
const TERM_HEAD: usize = 420usize;
const TERM_TAIL: usize = 150usize;
/// Rendering stops here, however large the term is.
const TERM_LIMIT: usize = 6000usize;

struct ProofNote {
    owner: String,
    at: u32,
    text: String,
}

impl Drop for ProofNote {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ProofNote { owner, at: _, text } = self;
        let _ = (owner, text);
    }
}

pub struct ProofDiag {
    /// Source texts by file index.
    srcs: Vec<String>,
    /// The file of each function and law, and where in it each is defined.
    owner_files: Vec<(String, u32, u32)>,
    /// Display names of free variables.
    fv_names: Vec<(u32, String)>,
    notes: Vec<ProofNote>,
}

impl Drop for ProofDiag {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ProofDiag { srcs, owner_files, fv_names, notes } = self;
        let _ = (srcs, owner_files, fv_names, notes);
    }
}

pub(crate) fn push_dec(out: &mut String, v: u64) with Alloc + div {
    if v >= 10u64 { push_dec(out, v / 10u64); }
    let d = v % 10u64;
    out.push_str(if d == 0u64 { "0" } else if d == 1u64 { "1" } else if d == 2u64 { "2" }
        else if d == 3u64 { "3" } else if d == 4u64 { "4" } else if d == 5u64 { "5" }
        else if d == 6u64 { "6" } else if d == 7u64 { "7" } else if d == 8u64 { "8" } else { "9" });
}

fn tail_eq(a: &[u8], ai: usize, b: &[u8], bi: usize) -> bool with div {
    if a.len() - ai != b.len() - bi { return false; }
    for k in 0usize..a.len() - ai {
        if a[ai + k] != b[bi + k] { return false; }
    }
    true
}

fn last_segment_start(p: &[u8]) -> usize with div {
    let mut start = 0usize;
    for i in 0usize..p.len() {
        if p[i] == b':' { start = i + 1usize; }
    }
    start
}

/// Two names of one function: equal paths, or a bare name and a path ending in it.
fn same_owner(a: &str, b: &str) -> bool with div {
    let x = a.as_bytes();
    let y = b.as_bytes();
    if tail_eq(x, 0usize, y, 0usize) { return true; }
    let xs = last_segment_start(x);
    let ys = last_segment_start(y);
    (xs == 0usize || ys == 0usize) && tail_eq(x, xs, y, ys)
}

/// Appends `bytes[lo..hi]`, moved to character boundaries.
fn push_span(out: &mut String, bytes: &[u8], lo: usize, hi: usize) with Alloc + div {
    let mut a = lo;
    let mut b = hi;
    while a < b && (bytes[a] & 192u8) == 128u8 { a += 1usize; }
    while b > a && b < bytes.len() && (bytes[b] & 192u8) == 128u8 { b -= 1usize; }
    let mut buf = Vec::<u8>::with_capacity(b - a);
    for i in a..b { buf.push(bytes[i]); }
    if let Result::Ok(s) = from_utf8(buf.as_slice()) { out.push_str(s); }
}

impl ProofDiag {
    pub fn new() -> ProofDiag {
        ProofDiag { srcs: Vec::new(), owner_files: Vec::new(), fv_names: Vec::new(), notes: Vec::new() }
    }

    /// The source texts, once; a later crate of the same run keeps the first set.
    pub fn set_sources(&mut self, srcs: &[String]) with Alloc + div {
        if self.srcs.len() > 0usize { return; }
        for i in 0usize..srcs.len() { self.srcs.push(srcs[i].clone()); }
    }

    pub fn set_owner(&mut self, owner: &str, file: u32, at: u32) with Alloc {
        self.owner_files.push((String::from_str(owner), file, at));
    }

    pub fn name_fvar(&mut self, fv: FVarId, name: &str) with Alloc {
        self.fv_names.push((fv.index(), String::from_str(name)));
    }

    /// Records `text` about `owner` at byte offset `at` of its file, once.
    pub fn note(&mut self, owner: &str, at: u32, text: String) with Alloc + div {
        if self.notes.len() >= MAX_NOTES { return; }
        let mut own: usize = 0usize;
        for i in 0usize..self.notes.len() {
            let n = &self.notes[i];
            if !same_owner(n.owner.as_str(), owner) { continue; }
            own += 1usize;
            if n.at == at
                && tail_eq(n.text.as_str().as_bytes(), 0usize, text.as_str().as_bytes(), 0usize)
            {
                return;
            }
        }
        if own >= MAX_OWN_NOTES { return; }
        self.notes.push(ProofNote { owner: String::from_str(owner), at, text });
    }

    /// `` `owner` line N `source` ``, as far as they are known. Without `at`, where `owner` is
    /// defined.
    pub fn place(&self, owner: &str, at: u32) -> String with Alloc + div {
        let mut out = String::from_str("`");
        out.push_str(owner);
        out.push_str("`");
        if self.srcs.len() == 0usize { return out; }
        let mut file: usize = if self.srcs.len() == 1usize { 0usize } else { self.srcs.len() };
        let mut off = at;
        for i in 0usize..self.owner_files.len() {
            if same_owner(self.owner_files[i].0.as_str(), owner) {
                file = self.owner_files[i].1 as usize;
                if off == NO_OFFSET { off = self.owner_files[i].2; }
                break;
            }
        }
        if off == NO_OFFSET || file >= self.srcs.len() { return out; }
        let bytes = self.srcs[file].as_str().as_bytes();
        if (off as usize) >= bytes.len() { return out; }
        let mut line: u64 = 1u64;
        let mut start: usize = 0usize;
        for i in 0usize..off as usize {
            if bytes[i] == b'\n' {
                line = line.wrapping_add(1u64);
                start = i + 1usize;
            }
        }
        while start < bytes.len() && (bytes[start] == b' ' || bytes[start] == b'\t') { start += 1usize; }
        let mut end = start;
        while end < bytes.len() && bytes[end] != b'\n' { end += 1usize; }
        out.push_str(" line ");
        push_dec(&mut out, line);
        out.push_str(" `");
        if end - start > 100usize {
            push_span(&mut out, bytes, start, start + 100usize);
            out.push_str("...");
        } else {
            push_span(&mut out, bytes, start, end);
        }
        out.push_str("`");
        out
    }

    /// Every note about `owner`, one indented entry each.
    pub fn report(&self, owner: &str) -> String with Alloc + div {
        let mut out = String::new();
        let mut shown: usize = 0usize;
        let mut hidden: usize = 0usize;
        for i in 0usize..self.notes.len() {
            let n = &self.notes[i];
            if !same_owner(n.owner.as_str(), owner) { continue; }
            if shown == MAX_PRINTED {
                hidden += 1usize;
                continue;
            }
            shown += 1usize;
            let place = self.place(n.owner.as_str(), n.at);
            out.push_str("  note: ");
            out.push_str(place.as_str());
            out.push_str(": ");
            out.push_str(n.text.as_str());
            out.push_str("\n");
        }
        if hidden > 0usize {
            out.push_str("  note: ");
            push_dec(&mut out, hidden as u64);
            out.push_str(" more not shown\n");
        }
        out
    }

    /// `t` in a source-like syntax, its middle elided when long. `unit_ns` is left out of names.
    pub fn term(&self, arena: &TermArena, prop_ty: TermId, unit_ns: &str, t: TermId) -> String with Alloc + div {
        let mut st = PpState { out: String::new(), binders: Vec::new(), anon: Vec::new(), nodes: 20000u32 };
        pp(arena, prop_ty, unit_ns, &self.fv_names, &mut st, t, 0u8, 200u32);
        let bytes = st.out.as_str().as_bytes();
        if bytes.len() <= TERM_HEAD + TERM_TAIL { return st.out.clone(); }
        let mut out = String::new();
        push_span(&mut out, bytes, 0usize, TERM_HEAD);
        out.push_str(" [...] ");
        push_span(&mut out, bytes, bytes.len() - TERM_TAIL, bytes.len());
        out
    }
}

struct PpState {
    out: String,
    /// Names of the binders entered, innermost last.
    binders: Vec<String>,
    /// Free variables without a name, numbered by first appearance.
    anon: Vec<u32>,
    nodes: u32,
}

impl Drop for PpState {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let PpState { out, binders, anon, nodes: _ } = self;
        let _ = (out, binders, anon);
    }
}

fn name_text(arena: &TermArena, unit_ns: &str, name: NameId) -> String with Alloc + div {
    let full = arena.names().materialize(name);
    let comps = full.components();
    let mut s = String::new();
    let mut first = 0usize;
    if comps.len() > 1usize {
        if let NameComponent::Str(seg) = &comps[0usize] {
            if tail_eq(seg.as_str().as_bytes(), 0usize, unit_ns.as_bytes(), 0usize) { first = 1usize; }
        }
    }
    for i in first..comps.len() {
        if i > first { s.push_str("."); }
        match &comps[i] {
            NameComponent::Str(seg) => s.push_str(seg.as_str()),
            NameComponent::Num(k) => push_dec(&mut s, *k),
        }
    }
    s
}

fn is_name(s: &String, lit: &str) -> bool with div {
    tail_eq(s.as_str().as_bytes(), 0usize, lit.as_bytes(), 0usize)
}

/// The operator a binary constant is printed as, and its precedence (`0` = none).
fn infix(s: &String) -> (&str, u8) with div {
    if is_name(s, "Eq") { return (" == ", 4u8); }
    if is_name(s, "And") { return (" && ", 3u8); }
    if is_name(s, "Or") { return (" || ", 2u8); }
    if is_name(s, "Iff") { return (" <-> ", 1u8); }
    if is_name(s, "Nat.lt") { return (" < ", 4u8); }
    if is_name(s, "Nat.le") { return (" <= ", 4u8); }
    if is_name(s, "Nat.add") { return (" + ", 5u8); }
    if is_name(s, "Nat.sub") { return (" - ", 5u8); }
    if is_name(s, "Nat.mul") { return (" * ", 6u8); }
    if is_name(s, "Nat.div") { return (" / ", 6u8); }
    if is_name(s, "Nat.mod") { return (" % ", 6u8); }
    if is_name(s, "List.append") { return (" ++ ", 5u8); }
    if is_name(s, "List.cons") { return (" :: ", 5u8); }
    ("", 0u8)
}

fn pp(
    arena: &TermArena, prop_ty: TermId, unit_ns: &str, fvs: &Vec<(u32, String)>,
    st: &mut PpState, t: TermId, prec: u8, depth: u32,
) with Alloc + div {
    if st.nodes == 0u32 || st.out.len() >= TERM_LIMIT { return; }
    st.nodes -= 1u32;
    if depth == 0u32 {
        st.out.push_str("...");
        return;
    }
    let d = depth - 1u32;
    match arena.term_node(t) {
        TermNode::BVar(i) => {
            let n = st.binders.len();
            if (i as usize) < n {
                let b = st.binders[n - 1usize - (i as usize)].clone();
                st.out.push_str(b.as_str());
            } else {
                st.out.push_str("#");
                push_dec(&mut st.out, i as u64);
            }
        }
        TermNode::FVar(fv) => {
            let mut k = fvs.len();
            while k > 0usize {
                k -= 1usize;
                if fvs[k].0 == fv.index() {
                    st.out.push_str(fvs[k].1.as_str());
                    return;
                }
            }
            let mut at = st.anon.len();
            for j in 0usize..st.anon.len() {
                if st.anon[j] == fv.index() { at = j; break; }
            }
            if at == st.anon.len() { st.anon.push(fv.index()); }
            st.out.push_str("?");
            push_dec(&mut st.out, (at + 1usize) as u64);
        }
        TermNode::Sort(_) => st.out.push_str(if t == prop_ty { "Prop" } else { "Type" }),
        TermNode::Const { name, .. } => {
            let s = name_text(arena, unit_ns, name);
            if is_name(&s, "List.nil") { st.out.push_str("[]"); } else { st.out.push_str(s.as_str()); }
        }
        TermNode::App { .. } => pp_app(arena, prop_ty, unit_ns, fvs, st, t, prec, d),
        TermNode::Lam { dom, body, .. } => {
            pp_binder(arena, prop_ty, unit_ns, fvs, st, t, "fun (", " => ", dom, body, prec, d);
        }
        TermNode::ForallE { dom, body, .. } => {
            if arena.loose_bvar_bound(body) == 0u32 {
                if prec > 1u8 { st.out.push_str("("); }
                pp(arena, prop_ty, unit_ns, fvs, st, dom, 2u8, d);
                st.out.push_str(" -> ");
                st.binders.push(String::from_str("_"));
                pp(arena, prop_ty, unit_ns, fvs, st, body, 1u8, d);
                let _ = st.binders.pop();
                if prec > 1u8 { st.out.push_str(")"); }
            } else {
                pp_binder(arena, prop_ty, unit_ns, fvs, st, t, "forall (", ", ", dom, body, prec, d);
            }
        }
        TermNode::LetE { val, body, .. } => {
            if prec > 0u8 { st.out.push_str("("); }
            st.out.push_str("let ");
            let mut b = String::from_str("v");
            push_dec(&mut b, st.binders.len() as u64);
            st.out.push_str(b.as_str());
            st.out.push_str(" := ");
            pp(arena, prop_ty, unit_ns, fvs, st, val, 0u8, d);
            st.out.push_str("; ");
            st.binders.push(b);
            pp(arena, prop_ty, unit_ns, fvs, st, body, 0u8, d);
            let _ = st.binders.pop();
            if prec > 0u8 { st.out.push_str(")"); }
        }
        TermNode::NatLit(n) => match n {
            NatLitData::Small(v) => push_dec(&mut st.out, v),
            _ => st.out.push_str("<bignum>"),
        },
        TermNode::StrLit(_) => st.out.push_str("<string>"),
        TermNode::Proj { field_idx, expr, .. } => {
            pp(arena, prop_ty, unit_ns, fvs, st, expr, 7u8, d);
            st.out.push_str(".");
            push_dec(&mut st.out, field_idx as u64);
        }
    }
}

fn pp_binder(
    arena: &TermArena, prop_ty: TermId, unit_ns: &str, fvs: &Vec<(u32, String)>, st: &mut PpState,
    t: TermId, open: &str, sep: &str, dom: TermId, body: TermId, prec: u8, depth: u32,
) with Alloc + div {
    let mut b = name_text(arena, unit_ns, arena.binder_display_name(t));
    if b.len() == 0usize {
        b = String::from_str("v");
        push_dec(&mut b, st.binders.len() as u64);
    }
    if prec > 0u8 { st.out.push_str("("); }
    st.out.push_str(open);
    st.out.push_str(b.as_str());
    st.out.push_str(" : ");
    pp(arena, prop_ty, unit_ns, fvs, st, dom, 0u8, depth);
    st.out.push_str(")");
    st.out.push_str(sep);
    st.binders.push(b);
    pp(arena, prop_ty, unit_ns, fvs, st, body, 0u8, depth);
    let _ = st.binders.pop();
    if prec > 0u8 { st.out.push_str(")"); }
}

fn is_const(arena: &TermArena, unit_ns: &str, t: TermId, lit: &str) -> bool with Alloc + div {
    if let TermNode::Const { name, .. } = arena.term_node(t) {
        let s = name_text(arena, unit_ns, name);
        return is_name(&s, lit);
    }
    false
}

/// Prints `t` as `[a, b]` if it is a list of known length.
fn pp_list(
    arena: &TermArena, prop_ty: TermId, unit_ns: &str, fvs: &Vec<(u32, String)>, st: &mut PpState,
    t: TermId, depth: u32,
) -> bool with Alloc + div {
    let mut items = Vec::<TermId>::new();
    let mut tail = t;
    while items.len() < 256usize {
        let TermNode::App { fun, arg: rest } = arena.term_node(tail) else { return false; };
        if is_const(arena, unit_ns, fun, "List.nil") {
            st.out.push_str("[");
            for i in 0usize..items.len() {
                if i > 0usize { st.out.push_str(", "); }
                pp(arena, prop_ty, unit_ns, fvs, st, items[i], 0u8, depth);
            }
            st.out.push_str("]");
            return true;
        }
        let TermNode::App { fun: with_type, arg: item } = arena.term_node(fun) else { return false; };
        let TermNode::App { fun: cons, .. } = arena.term_node(with_type) else { return false; };
        if !is_const(arena, unit_ns, cons, "List.cons") { return false; }
        items.push(item);
        tail = rest;
    }
    false
}

fn pp_app(
    arena: &TermArena, prop_ty: TermId, unit_ns: &str, fvs: &Vec<(u32, String)>, st: &mut PpState,
    t: TermId, prec: u8, depth: u32,
) with Alloc + div {
    // `args` holds the last argument first.
    let mut args = Vec::<TermId>::new();
    let mut head = t;
    loop {
        match arena.term_node(head) {
            TermNode::App { fun, arg } => {
                args.push(arg);
                head = fun;
            }
            _ => break,
        }
        if args.len() >= 64usize { break; }
    }
    let n = args.len();
    if let TermNode::Const { name, .. } = arena.term_node(head) {
        let s = name_text(arena, unit_ns, name);
        let (op, p) = infix(&s);
        // `Eq`, `List.append` and `List.cons` take the type first.
        let typed = is_name(&s, "Eq") || is_name(&s, "List.append") || is_name(&s, "List.cons");
        if p > 0u8 && n == (if typed { 3usize } else { 2usize }) {
            let cons = is_name(&s, "List.cons");
            if cons && pp_list(arena, prop_ty, unit_ns, fvs, st, t, depth) { return; }
            // `::`, `&&` and `||` associate to the right, arithmetic and `++` to the left.
            let right = cons || p == 2u8 || p == 3u8;
            let left = !cons && p >= 5u8;
            if prec > p { st.out.push_str("("); }
            pp(arena, prop_ty, unit_ns, fvs, st, args[1usize], if left { p } else { p + 1u8 }, depth);
            st.out.push_str(op);
            pp(arena, prop_ty, unit_ns, fvs, st, args[0usize], if right { p } else { p + 1u8 }, depth);
            if prec > p { st.out.push_str(")"); }
            return;
        }
        if n == 1usize && is_name(&s, "List.nil") {
            st.out.push_str("[]");
            return;
        }
        if n == 1usize && is_name(&s, "Not") {
            st.out.push_str("!");
            pp(arena, prop_ty, unit_ns, fvs, st, args[0usize], 7u8, depth);
            return;
        }
    }
    if prec >= 7u8 { st.out.push_str("("); }
    pp(arena, prop_ty, unit_ns, fvs, st, head, 7u8, depth);
    let mut i = n;
    while i > 0usize {
        i -= 1usize;
        if st.nodes == 0u32 || st.out.len() >= TERM_LIMIT { break; }
        st.out.push_str(" ");
        pp(arena, prop_ty, unit_ns, fvs, st, args[i], 7u8, depth);
    }
    if prec >= 7u8 { st.out.push_str(")"); }
}
