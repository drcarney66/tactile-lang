//! A lexer and a Pratt parser for `e ::= int | name | -e | !e | e op e | (e) | let name = e in e`, written in the
//! settled Tactile syntax. An unknown byte or a missing token is reported through `Diag` and parsing goes on; an oversized
//! literal or source and nesting past `MAX_DEPTH` fail through `Fail<ParseErr>`.
#![auto(std::spec::seq)]

/// A byte range of the source; `lex` refuses a source longer than `u32::MAX` bytes.
#[derive(Copy, Eq)]
pub struct Span { pub lo: u32, pub hi: u32 }
#[derive(Copy, Eq)]
pub enum BinOp { Or, And, Eq, Ne, Lt, Le, Add, Sub, Mul, Div }
#[derive(Copy, Eq)]
pub enum UnOp { Neg, Not }
#[derive(Copy, Eq)]
pub enum Tok { Int(u64), Ident, Op(BinOp), Bang, Assign, LParen, RParen, Let, In, Eof }
#[derive(Copy, Eq)]
pub struct Token { pub tok: Tok, pub span: Span }

pub enum Expr {
    Int(u64),
    Var(Span),
    Unary(UnOp, Box<Expr>),
    Binary(BinOp, Box<Expr>, Box<Expr>),
    Let(Span, Box<Expr>, Box<Expr>),
    Error(Span),                                // a diagnostic was reported here and no expression could be read
}

#[derive(Copy, Eq)]
pub enum DiagKind { UnknownByte(u8), Expected(Tok), ExpectedExpr, Trailing }
#[derive(Copy, Eq)]
pub struct Diagnostic { pub kind: DiagKind, pub span: Span }
#[derive(Copy, Eq)]
pub enum ParseErr { TooLong, IntTooLarge(Span), TooDeep(Span), Rejected(Diagnostic) }

/// A problem the parser steps over; the handler decides what to keep.
#[derive(Recorder)]
pub effect Diag { fn report(d: Diagnostic); }                 // tail-resumptive: every arm resumes; generates `Diag::recorder()`

pub const MAX_DEPTH: u32 = 200;
pub const MAX_DIAGS: usize = 64;
pub const PREFIX_BP: u8 = 11;                                  // prefix operators bind tighter than any binary one

fn diag(kind: DiagKind, span: Span) { Diag::report(Diagnostic { kind, span }) }   // private: the row is inferred

/// A cursor over source bytes.
pub struct Lexer {
    src: &[u8],
    pos: usize,
} invariant {
    self.pos <= self.src.len() && self.src.len() <= u32::MAX
}

impl Lexer {
    /// What `pub` contracts may say about a `Lexer`, whose fields are private; module-open by default.
    pub ghost fn input(&self) -> (s: Seq<u8>)
        ensures s.len() <= u32::MAX
    {
        self.src.view()
    }

    pub ghost fn pos(&self) -> (p: usize)
        ensures p <= self.input().len()
    {
        self.pos
    }

    pub fn new(src: &[u8]) -> (lx: Lexer)
        requires src.len() <= u32::MAX
        ensures lx.input() == src.view() && lx.pos() == 0
    {
        Lexer { src, pos: 0 }
    }

    /// The source text of `sp`; `from *self` narrows the result's loan set to `self`'s carried loan (`src`), not `self`.
    pub fn text(&self, sp: Span) -> (r: &[u8]) from *self
        requires sp.lo <= sp.hi && sp.hi <= self.input().len()
        ensures r.view() == self.input()[sp.lo..sp.hi]
    {
        &self.src[sp.lo as usize..sp.hi as usize]
    }

    /// The next token: blanks are skipped, a byte no token starts with is reported and skipped, and `Eof` repeats.
    /// Per byte, one load and one class test; one `Diag::report` call per unknown byte.
    pub fn next_token(&mut self) -> (t: Token) with Diag + Fail<ParseErr>
        ensures self.input() == old(self).input() && old(self).pos() <= self.pos()
        ensures t.tok == Tok::Eof || old(self).pos() < self.pos()
        ensures t.span.lo <= t.span.hi && t.span.hi == self.pos()
    {
        loop
            invariant self.invariant()
            invariant self.src == old(self).src && old(self).pos <= self.pos
            decreases self.src.len() - self.pos
        {
            self.eat_while(|b| b.is_ascii_whitespace());
            let start = self.pos;
            let tok = match self.peek() {
                None => Tok::Eof,
                Some(b'0'..=b'9') => Tok::Int(self.number()),
                Some(b'a'..=b'z' | b'A'..=b'Z' | b'_') => {
                    self.pos += 1;
                    self.eat_while(|b| b == b'_' || b.is_ascii_alphanumeric());
                    match &self.src[start..self.pos] { b"let" => Tok::Let, b"in" => Tok::In, _ => Tok::Ident }
                }
                Some(b) => match self.punct() {
                    Some(t) => t,
                    None => {
                        self.pos += 1;
                        diag(DiagKind::UnknownByte(b), self.span_from(start));
                        continue;
                    }
                },
            };
            break Token { tok, span: self.span_from(start) };
        }
    }

    /// The byte at the cursor.
    open fn peek(&self) -> Option<u8> {
        if self.pos < self.src.len() { Some(self.src[self.pos]) } else { None }
    }

    /// The span from `start` to the cursor.
    open fn span_from(&self, start: usize) -> Span
        requires start <= self.pos && self.invariant()
    {
        Span { lo: u32::narrow(start), hi: u32::narrow(self.pos) }
    }

    /// Moves past the bytes `keep` accepts.
    fn eat_while<F: Fn(u8) -> bool>(&mut self, keep: F)
        requires self.pos <= self.src.len() && forall b: u8 { keep.requires(b) }
        ensures self.src == old(self).src && old(self).pos <= self.pos && self.pos <= self.src.len()
    {
        while let Some(b) = self.peek() && keep(b)
            invariant self.src == old(self).src && old(self).pos <= self.pos && self.pos <= self.src.len()
            decreases self.src.len() - self.pos
        {
            self.pos += 1;
        }
    }

    /// A decimal literal whose first digit is at the cursor; fails if its value does not fit in a `u64`.
    fn number(&mut self) -> (v: u64) with Fail<ParseErr>
        requires self.pos < self.src.len() && self.invariant() && self.src[self.pos].is_ascii_digit()
        ensures self.src == old(self).src && old(self).pos < self.pos && self.pos <= self.src.len()
        ensures v == dec_value(self.src.view()[old(self).pos..self.pos])
        exits self.src == old(self).src && self.invariant()
    {
        let start = self.pos;
        let mut v = (self.src[start] - b'0') as u64;
        self.pos += 1;
        while let Some(b @ b'0'..=b'9') = self.peek()
            invariant self.invariant() && self.src == old(self).src && start < self.pos
            invariant value: v == dec_value(self.src.view()[start..self.pos]) by crush([dec_value])
            decreases self.src.len() - self.pos
        {
            let d = (b - b'0') as u64;
            assert dec_value(self.src.view()[start..self.pos + 1]) == v * 10 + d
                by crush([dec_value_push, Seq::slice_push]);                  // `Seq::slice_push`: std's name, a guess
            v = v.checked_mul(10)
                .and_then(|x| x.checked_add(d))
                .ok_or_else(|| ParseErr::IntTooLarge(self.span_from(start)))?;   // `u64` is not `Try`: `?` fails
            self.pos += 1;
        }
        v
    }

    /// An operator or a bracket at the cursor, longest match first; `None`, cursor unmoved, if none starts here.
    fn punct(&mut self) -> (t: Option<Tok>)
        requires self.pos < self.src.len()
        ensures self.src == old(self).src && self.pos <= self.src.len()
        ensures match t { Some(_) => old(self).pos < self.pos, None => old(self).pos == self.pos }
    {
        let (tok, n) = match &self.src[self.pos..] {
            [b'=', b'=', ..] => (Tok::Op(BinOp::Eq), 2),
            [b'!', b'=', ..] => (Tok::Op(BinOp::Ne), 2),
            [b'<', b'=', ..] => (Tok::Op(BinOp::Le), 2),
            [b'&', b'&', ..] => (Tok::Op(BinOp::And), 2),
            [b'|', b'|', ..] => (Tok::Op(BinOp::Or), 2),
            [b'<', ..] => (Tok::Op(BinOp::Lt), 1),
            [b'+', ..] => (Tok::Op(BinOp::Add), 1),
            [b'-', ..] => (Tok::Op(BinOp::Sub), 1),
            [b'*', ..] => (Tok::Op(BinOp::Mul), 1),
            [b'/', ..] => (Tok::Op(BinOp::Div), 1),
            [b'!', ..] => (Tok::Bang, 1),
            [b'=', ..] => (Tok::Assign, 1),
            [b'(', ..] => (Tok::LParen, 1),
            [b')', ..] => (Tok::RParen, 1),
            _ => return None,
        };
        self.pos += n;
        Some(tok)
    }
}

/// The tokens of `src`, ending in `Eof`.
/// Linear in `src.len()`; the vector grows by doubling.
pub fn lex(src: &[u8]) -> (toks: Vec<Token>) with Diag + Fail<ParseErr> + Alloc
    ensures toks.len() > 0 && toks[toks.len() - 1].tok == Tok::Eof
{
    if src.len() > u32::MAX as usize { Fail::fail(ParseErr::TooLong) }    // a contract writes `src.len() > u32::MAX`
    let mut lx = Lexer::new(src);
    let mut toks = Vec::new();
    loop
        invariant lx.input() == src.view() && lx.pos() <= src.len()
        decreases src.len() - lx.pos()
    {
        let t = lx.next_token();
        toks.push(t);
        if t.tok == Tok::Eof { break toks; }
    }
}

/// Binding powers: an operator takes a left operand when `l` exceeds the caller's minimum, and its right one above `r`.
pub open fn bp(op: BinOp) -> (l: u8, r: u8)
    ensures 0 < l && r == l + 1 && r < PREFIX_BP
{
    match op {                                           // bare variants resolve through `BinOp`
        Or => (1, 2),
        And => (3, 4),
        Eq | Ne | Lt | Le => (5, 6),
        Add | Sub => (7, 8),
        Mul | Div => (9, 10),
    }
}

impl Tok {
    pub open(pub) fn binop(self) -> Option<BinOp> { if let Tok::Op(op) = self { Some(op) } else { None } }
}

/// Recursive descent over a token vector that ends in `Eof`.
pub struct Parser {
    toks: Vec<Token>,
    pos: usize,
    depth: u32,
} invariant {
    self.pos < self.toks.len() && self.toks[self.toks.len() - 1].tok == Tok::Eof && self.depth <= MAX_DEPTH
}

impl Parser {
    /// `self` is `before` moved forward: the same tokens and depth, the cursor not behind, `Parser::invariant` kept.
    ghost fn advanced(&self, before: Parser) -> bool {
        self.invariant() && self.toks == before.toks && self.depth == before.depth && before.pos <= self.pos
    }

    pub fn new(toks: Vec<Token>) -> Parser
        requires toks.len() > 0 && toks[toks.len() - 1].tok == Tok::Eof
    {
        Parser { toks, pos: 0, depth: 0 }
    }

    pub open fn at_eof(&self) -> bool { self.toks[self.pos].tok == Tok::Eof }   // `pub`: assumes `Parser::invariant`

    open fn peek(&self) -> Token
        requires self.invariant()                                                // private: requires it explicitly
    {
        self.toks[self.pos]
    }

    /// The current token; the cursor moves past it unless it is `Eof`.
    fn bump(&mut self) -> (t: Token)
        requires self.invariant()
        ensures self.advanced(old(self)) && t == old(self).peek()
        ensures t.tok == Tok::Eof || self.pos == old(self).pos + 1
    {
        let t = self.peek();
        if t.tok != Tok::Eof { self.pos += 1; }
        t
    }

    /// Moves past `want`, or reports that it is missing and stays.
    fn expect(&mut self, want: Tok)
        requires self.invariant()
        ensures self.advanced(old(self))
    {
        let t = self.peek();
        if t.tok == want { self.bump(); } else { diag(DiagKind::Expected(want), t.span); }
    }

    /// The binary operator at the cursor, with its binding powers.
    open fn binop_ahead(&self) -> Option<(BinOp, u8, u8)>
        requires self.invariant()
    {
        let op = self.peek().tok.binop()?;                         // `Option` is `Try`: this `?` returns `None`
        let (l, r) = bp(op);
        Some((op, l, r))
    }

    /// An expression whose binary operators all have a left power above `min`.
    fn expr(&mut self, min: u8) -> Expr with Diag + Fail<ParseErr> + Alloc
        requires self.invariant()
        ensures self.advanced(old(self)) && (old(self).at_eof() || old(self).pos < self.pos)
        exits self.advanced(old(self))
        decreases (self.toks.len() - self.pos, 1)                  // `self` at entry; `ensures` and `exits` read the exit
    {
        let mut lhs = self.prefix();
        while let Some((op, l, r)) = self.binop_ahead() && l > min
            invariant self.advanced(old(self)) && (old(self).at_eof() || old(self).pos < self.pos)
            decreases self.toks.len() - self.pos
        {
            let at = self.bump().span;
            let rhs = self.nested(r, at);                          // `r == l + 1`: left-associative
            lhs = Expr::Binary(op, Box::new(lhs), Box::new(rhs));
        }
        lhs
    }

    /// A literal, a name, a prefix operator and its operand, a parenthesized expression, or `let`.
    fn prefix(&mut self) -> Expr with Diag + Fail<ParseErr> + Alloc
        requires self.invariant()
        ensures self.advanced(old(self)) && (old(self).at_eof() || old(self).pos < self.pos)
        exits self.advanced(old(self))
        decreases (self.toks.len() - self.pos, 0)
    {
        let t = self.bump();
        match t.tok {
            Tok::Int(v) => Expr::Int(v),
            Tok::Ident => Expr::Var(t.span),
            Tok::Op(BinOp::Sub) => Expr::Unary(UnOp::Neg, Box::new(self.nested(PREFIX_BP, t.span))),
            Tok::Bang => Expr::Unary(UnOp::Not, Box::new(self.nested(PREFIX_BP, t.span))),
            Tok::LParen => {
                let e = self.nested(0, t.span);
                self.expect(Tok::RParen);
                e
            }
            Tok::Let => {
                let name = self.bump();
                let Token { tok: Tok::Ident, span: var } = name else {
                    diag(DiagKind::Expected(Tok::Ident), name.span);
                    return Expr::Error(name.span);
                };
                self.expect(Tok::Assign);
                let value = self.nested(0, t.span);
                self.expect(Tok::In);
                Expr::Let(var, Box::new(value), Box::new(self.nested(0, t.span)))
            }
            _ => {
                diag(DiagKind::ExpectedExpr, t.span);                // `Eof` included: then nothing was consumed
                Expr::Error(t.span)
            }
        }
    }

    /// `expr(min)` one level deeper. The depth bound is what bounds this parser's stack.
    fn nested(&mut self, min: u8, at: Span) -> Expr with Diag + Fail<ParseErr> + Alloc
        requires self.invariant()
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.toks.len() - self.pos, 2)
    {
        let d = self.depth;
        if d == MAX_DEPTH { Fail::fail(ParseErr::TooDeep(at)) }
        self.depth = d + 1;
        defer { self.depth = d; }                                   // runs on every non-trap exit, `Fail`'s included
        self.expr(min)
    }

    /// One expression, then the end of input; tokens after the expression are reported once and skipped.
    /// Linear in the tokens; one `Box` per node, and one exit test after each call that can `Fail`.
    pub fn program(&mut self) -> Expr with Diag + Fail<ParseErr> + Alloc
        ensures self.at_eof()
    {
        let e = self.expr(0);                                       // `expr`'s `exits` re-establishes `Parser::invariant` on `Fail`
        if !self.at_eof() {
            diag(DiagKind::Trailing, self.peek().span);
            self.pos = self.toks.len() - 1;                         // the `Eof` token: `Parser::invariant` holds again
        }
        e
    }
}

/// Lexes and parses `src`: the tree or the failure, and the first `MAX_DIAGS` diagnostics.
/// Linear in `src.len()`; each report is one call through the handler's capability.
pub fn parse(src: &[u8]) -> (tree: Result<Expr, ParseErr>, diags: Vec<Diagnostic>) with Alloc
    ensures diags.len() <= MAX_DIAGS
{
    let mut diags = Vec::new();
    let tree = handle Ok(Parser::new(lex(src)).program()) invariant diags.len() <= MAX_DIAGS with {
        Diag::report(d) => { if diags.len() < MAX_DIAGS { diags.push(d); } resume }
        Fail::fail(e) => Err(e),
    };
    (tree, diags)
}

/// Parses `src` and rejects input with any diagnostic: for tools that take clean input or nothing.
pub fn parse_strict(src: &[u8]) -> Result<Expr, ParseErr> with Alloc {
    let mut first = None;
    let tree = handle Ok(Parser::new(lex(src)).program()) with {
        Diag::report(d) => {                                        // tail-resumptive arm: records first diagnostic and resumes
            if first.is_none() { first = Some(d); }
            resume
        }
        Fail::fail(e) => Err(e),
    };
    match first {
        Some(d) => Err(ParseErr::Rejected(d)),
        None => tree,
    }
}

/// The value of a run of ASCII digits, most significant first.
pub open(pub) ghost fn dec_value(s: Seq<u8>) -> Int
    decreases s.len()
{
    if s.len() == 0 { 0 } else { dec_value(s[..s.len() - 1]) * 10 + (s[s.len() - 1] - b'0') }
}

/// Appending a digit shifts the value one decimal place.
pub law dec_value_push(s: Seq<u8>, d: u8)
    ensures dec_value(s.push(d)) == dec_value(s) * 10 + (d - b'0')
{
    calc {
        dec_value(s.push(d));
        == dec_value(s.push(d)[..s.len()]) * 10 + (s.push(d)[s.len()] - b'0') by crush([dec_value]);
        == dec_value(s) * 10 + (d - b'0') by simp([Seq::push_prefix, Seq::push_last]);   // std's names, a guess
    }
}

/// `*` binds tighter than `+`, `+` than the comparisons, they than `&&`, and `&&` than `||`.
pub law precedence_ladder()
    ensures bp(BinOp::Mul).0 > bp(BinOp::Add).1 && bp(BinOp::Add).0 > bp(BinOp::Lt).1
        && bp(BinOp::Lt).0 > bp(BinOp::And).1 && bp(BinOp::And).0 > bp(BinOp::Or).1
    by eval;

/// Digits and blanks lex without a diagnostic, for every `Alloc` handler, whether or not `Fail` fires.
pub law digits_lex_cleanly(src: &[u8]) with Alloc
    requires forall i in 0..src.len() { src[i].is_ascii_digit() || src[i].is_ascii_whitespace() }
    ensures Diag::recorder().observe(|| handle Ok(lex(src)) with { Fail::fail(e) => Err(e) }).log.len() == 0
    by crush([lex::body, Lexer::next_token::body]);
