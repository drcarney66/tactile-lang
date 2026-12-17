//! Algebraic effects `Diag` (`#[derive(Recorder)]`) and `Fail<ParseErr>`, shared-slice `Lexer`,
//! effect-polymorphic parser, and a recorder observation law.
//!
//! Demonstrates:
//! - tail-resumptive `#[derive(Recorder)] pub effect Diag { fn report(d: Diagnostic); }`
//!   generating `Diag::recorder().observe(|| ..)`;
//! - non-resuming `Fail<ParseErr>` handled alongside `Diag` inside `handle Ok(parse_items(src)) with { .. }`;
//! - `Lexer` carrying a shared `&[u8]` slice with inferred loan set and `from *self` accessor;
//! - body-dependent law `junk_reported(src: &[u8]) with Alloc` citing `[parse_items::body]`.

use derive::copy::derive;
use derive::recorder::Recorder;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::fail::Fail;
use lang::ghost_num::Nat;
use lang::int::{isize, u8, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::cmp::View;
use std::mem::size_of;

/// Byte range `[lo, hi)` within a source slice.
#[derive(Copy, Eq)]
pub struct Span {
    pub lo: usize,
    pub hi: usize,
}

/// Non-fatal parser diagnostic reported through `Diag`.
#[derive(Copy, Eq)]
pub struct Diagnostic {
    pub span: Span,
    pub msg: &'static str,
}

impl Diagnostic {
    /// Builds a warning diagnostic at `span` with static message `msg`.
    pub open(pub) fn warn(span: Span, msg: &'static str) -> Diagnostic {
        Diagnostic { span, msg }
    }
}

/// Fatal parse error raised through `Fail<ParseErr>`.
#[derive(Copy, Eq)]
pub struct ParseErr {
    pub span: Span,
}

impl ParseErr {
    /// Builds a fatal parse error pointing at `span`.
    pub open(pub) fn at(span: Span) -> ParseErr {
        ParseErr { span }
    }
}

/// Token classification produced by `Lexer::next`.
#[derive(Copy, Eq)]
pub enum Kind {
    /// Ordinary item byte to parse and collect.
    Item,
    /// Skippable junk byte (`b'?'`) reported via `Diag`.
    Junk,
    /// Fatal syntax error byte (`b'!'`) reported via `Fail<ParseErr>`.
    Bad,
}

/// One scanned token with its kind, source span, and leading byte.
#[derive(Copy, Eq)]
pub struct Token {
    pub kind: Kind,
    pub span: Span,
    pub byte: u8,
}

/// One parsed item (1 byte, so `items.len() * size_of::<Item>() <= src.len() <= isize::MAX`).
#[derive(Copy, Eq)]
pub struct Item {
    pub byte: u8,
}

/// Tail-resumptive diagnostic reporting effect; `#[derive(Recorder)]` generates `Diag::recorder()`.
#[derive(Recorder)]
pub effect Diag {
    /// Records one diagnostic and always resumes.
    fn report(d: Diagnostic);
}

/// Shared-slice cursor over source bytes with inferred loan set.
pub struct Lexer {
    src: &[u8],
    pos: usize,
} invariant {
    self.pos <= self.src.len()
}

impl Lexer {
    /// Ghost view of the full source slice carried by `self`.
    pub ghost fn input(&self) -> Seq<u8> {
        self.src.view()
    }

    /// Ghost cursor position within `self.input()`.
    pub ghost fn pos(&self) -> usize {
        self.pos
    }

    /// Creates a new lexer positioned at byte `0` of `src`.
    pub fn new(src: &[u8]) -> (lx: Lexer)
        ensures lx.input() == src.view() && lx.pos() == 0
        ensures lx.remaining().len() == src.len()
    {
        Lexer { src, pos: 0usize }
    }

    /// Returns the unread tail of `self`'s source slice; `from *self` borrows only the carried `src` loan.
    pub fn remaining(&self) -> (rest: &[u8]) from *self
        ensures rest.len() == self.input().len() - self.pos()
    {
        &self.src[self.pos..]
    }

    /// Scans the next non-whitespace token, advancing `self.pos` strictly whenever `Some` is returned.
    pub fn next(&mut self) -> (tok: Option<Token>)
        ensures match tok {
            Some(_) => self.remaining().len() < old(self).remaining().len(),
            None => self.remaining().len() == 0,
        }
    {
        while self.pos < self.src.len()
            invariant old(self).pos <= self.pos && self.pos <= self.src.len()
            decreases self.src.len() - self.pos
        {
            let start = self.pos;
            let b = self.src[start];
            self.pos += 1usize;
            if b == b' ' || b == b'\t' || b == b'\n' || b == b'\r' {
                continue;
            }
            let kind = if b == b'!' {
                Kind::Bad
            } else if b == b'?' {
                Kind::Junk
            } else {
                Kind::Item
            };
            let span = Span { lo: start, hi: self.pos };
            return Option::Some(Token { kind, span, byte: b });
        }
        Option::None
    }
}

/// Parses one `Kind::Item` token without moving `lx` backwards.
pub fn parse_item(tok: Token, lx: &mut Lexer) -> (item: Item)
    ensures lx.remaining().len() <= old(lx).remaining().len()
    ensures item.byte == tok.byte
{
    let _ = lx.remaining().len();
    Item { byte: tok.byte }
}

/// Parses all items in `src`, reporting `Kind::Junk` via `Diag` and aborting on `Kind::Bad` via `Fail<ParseErr>`.
pub fn parse_items(src: &[u8]) -> Vec<Item> with Diag + Fail<ParseErr> + Alloc
{
    let mut items: Vec<Item> = Vec::new();
    let mut lx = Lexer::new(src);
    while let Some(tok) = lx.next()
        invariant items.len() + lx.remaining().len() <= src.len()
        decreases lx.remaining().len()
    {
        match tok.kind {
            Kind::Item => items.push(parse_item(tok, &mut lx)),
            Kind::Junk => Diag::report(Diagnostic::warn(tok.span, "skipped")),
            Kind::Bad => Fail::fail(ParseErr::at(tok.span)),
        }
    }
    items
}

/// Runs `parse_items` collecting every emitted `Diagnostic` even when `Fail<ParseErr>` aborts.
pub fn parse(src: &[u8]) -> (Result<Vec<Item>, ParseErr>, Vec<Diagnostic>) with Alloc
{
    let mut diags: Vec<Diagnostic> = Vec::new();
    let r = handle Result::Ok(parse_items(src)) with {
        Diag::report(d) => {
            if diags.len() < src.len() {
                diags.push(d);
            }
            resume
        }
        Fail::fail(e) => Result::Err(e),
    };
    (r, diags)
}

/// Ghost count of junk bytes (`b'?'`) in `src[i..]` before the first fatal byte (`b'!'`).
pub open(pub) ghost fn junk_before_bad_from(src: &[u8], i: Nat) -> Nat
    requires i <= src.len()
    decreases src.len() - i
{
    if i == src.len() {
        0
    } else if src[i] == b'!' {
        0
    } else if src[i] == b'?' {
        1 + junk_before_bad_from(src, i + 1)
    } else {
        junk_before_bad_from(src, i + 1)
    }
}

/// Ghost count of junk tokens in `src` before the first bad token.
pub open(pub) ghost fn junk_before_bad(src: &[u8]) -> Nat {
    junk_before_bad_from(src, 0)
}

/// One diagnostic per junk token before the first bad one, for every `Alloc` handler, whether or not `Fail` fires.
pub law junk_reported(src: &[u8]) with Alloc
    ensures Diag::recorder().observe(|| handle Result::Ok(parse_items(src)) with { Fail::fail(e) => Result::Err(e) }).log.len()
        == junk_before_bad(src)
    by crush([parse_items::body]);

/// Exercises `parse` on both succeeding (with warnings) and failing inputs.
pub fn main() -> u8 with Alloc {
    let (r1, d1) = parse(b"a?b?c");
    let (r2, d2) = parse(b"a?!?b");
    let ok1 = match r1 {
        Ok(items) => items.len() == 3usize && d1.len() == 2usize,
        Err(_) => false,
    };
    let ok2 = match r2 {
        Ok(_) => false,
        Err(err) => err.span.lo == 2usize && d2.len() == 1usize,
    };
    if ok1 && ok2 {
        0u8
    } else {
        1u8
    }
}
