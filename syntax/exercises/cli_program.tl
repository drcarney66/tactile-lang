//! `wc`: counts the lines, words and bytes of each file operand, or of standard input when there is none.
//! usage: wc [-lwc] [FILE]..
#![auto(std::spec::seq)]

// Assumed std surface: `os::{args, open, close}` and `io::{read, write}` are `World` operations whose
// contracts give `n <= len`; `os::{ExeTrace, ExeWorld}` and `MainModel::returns_with`; `io::{STDIN,
// STDOUT, STDERR}` and `Fd::from_raw`; `FmtBuf::{new, len, view, as_bytes, write_fmt}` over `#[lang("format")]`
// `FormatArgs::text`; the ghost `fmt::{dec, pad_left}`; `.view()` on slices and byte arrays.
use std::fmt::{self, FmtBuf, FmtError};
use std::io::{self, Fd};
use std::os::{self, ExeTrace, ExeWorld, OsError};

const CHUNK: usize = 16384;
/// The code a malformed flag's trap carries.
const USAGE: u16 = 2;

/// The outside world as `wc` sees it. `main` handles it with std's `os` and `io`; the laws, with `Host::script`.
pub effect Host {
    fn open(path: &[u8]) -> Result<Fd, OsError>;
    fn read(fd: Fd, buf: &mut [u8]) -> (r: Result<usize, OsError>)
        ensures match r { Ok(n) => n <= buf.len(), Err(_) => true };
    fn write(fd: Fd, bytes: &[u8]) -> (r: Result<usize, OsError>)
        ensures match r { Ok(n) => n <= bytes.len(), Err(_) => true };
    fn close(fd: Fd);

    open(pub) ghost fn script(input: Seq<u8>, start: Nat) -> Script {
        Script { input, start }
    }
}

/// Why an input was not counted, or a row not written.
pub enum WcError {
    Open(OsError),
    Read(OsError),
    Write(OsError),
    ShortWrite,
    TooLarge,
}

/// Everything `run` may do.
pub effect Wc = Host + Fail<WcError> + Alloc + div + trap;

/// ASCII white space, which separates words: space, and `\t` through `\r`.
pub open(pub) fn is_space(b: u8) -> bool {
    b == b' ' || (b'\t' <= b && b <= b'\r')
}

/// The newlines in `s`.
pub open(pub) ghost fn lines_of(s: Seq<u8>) -> Nat
    decreases s.len()
{
    if s.len() == 0 { 0 } else { lines_of(s[..s.len() - 1]) + if s[s.len() - 1] == b'\n' { 1 } else { 0 } }
}

/// Whether `s` ends inside a word.
pub open(pub) ghost fn ends_in_word(s: Seq<u8>) -> bool {
    s.len() > 0 && !is_space(s[s.len() - 1])
}

/// The words in `s`: maximal runs of bytes that are not white space.
pub open(pub) ghost fn words_of(s: Seq<u8>) -> Nat
    decreases s.len()
{
    if s.len() == 0 { return 0; }
    let init = s[..s.len() - 1];
    words_of(init) + if !is_space(s[s.len() - 1]) && !ends_in_word(init) { 1 } else { 0 }
}

/// One more byte: how each count moves.
law count_push(s: Seq<u8>, b: u8)
    ensures lines_of(s.push(b)) == lines_of(s) + if b == b'\n' { 1 } else { 0 }
    ensures words_of(s.push(b)) == words_of(s) + if !is_space(b) && !ends_in_word(s) { 1 } else { 0 }
    ensures ends_in_word(s.push(b)) == !is_space(b)
{
    by simp([lines_of, words_of, ends_in_word])
}

/// The counts of the bytes fed so far, and whether they end inside a word.
pub struct Counter {
    lines: u64,
    words: u64,
    bytes: u64,
    in_word: bool,
    ghost seen: Seq<u8>,
} invariant {
    self.bytes == self.seen.len() && self.lines == lines_of(self.seen) && self.words == words_of(self.seen)
        && self.in_word == ends_in_word(self.seen) && self.lines <= self.bytes && self.words <= self.bytes
}

/// The counts of one input.
#[derive(Copy, Eq)]
pub struct Counts {
    pub lines: u64,
    pub words: u64,
    pub bytes: u64,
}

impl Counter {
    pub fn new() -> (c: Counter)
        ensures c.seen() == Seq::empty()
    {
        Counter { lines: 0, words: 0, bytes: 0, in_word: false, ghost seen: Seq::empty() }
    }

    /// The bytes fed so far; module-open by default, abstract outside.
    pub ghost fn seen(&self) -> (s: Seq<u8>)
        ensures s.len() <= u64::MAX
    {
        self.seen
    }

    /// Counts `chunk` after the bytes fed so far.
    /// Per byte, one load, up to four compares and three adds; no check after proof.
    pub fn feed(&mut self, chunk: &[u8])
        requires self.seen().len() + chunk.len() <= u64::MAX
        ensures self.seen() == old(self).seen() ++ chunk.view()
    {
        for i in 0..chunk.len()
            invariant self.invariant()
            invariant fed: self.seen() == old(self).seen() ++ chunk.view()[..i]
        {
            let b = chunk[i];
            ghost count_push(self.seen, b);
            self.bytes += 1;
            if b == b'\n' { self.lines += 1; }
            let space = is_space(b);
            if !space && !self.in_word { self.words += 1; }
            self.in_word = !space;
            ghost self.seen = self.seen.push(b);
        }
    }

    /// The counts so far.
    pub fn counts(&self) -> (k: Counts)
        ensures k.lines == lines_of(self.seen()) && k.words == words_of(self.seen())
        ensures k.bytes == self.seen().len()
    {
        Counts { lines: self.lines, words: self.words, bytes: self.bytes }
    }
}

/// Which counts to print; `wc` prints all three when no flag picks one.
#[derive(Copy, Eq)]
pub struct Mode {
    pub lines: bool,
    pub words: bool,
    pub bytes: bool,
}

impl Mode {
    pub const NONE: Mode = Mode { lines: false, words: false, bytes: false };
    pub const ALL: Mode = Mode { lines: true, words: true, bytes: true };
}

/// Feeds everything `fd` yields to `c`, until end of file; `got` is what the reads returned.
/// One `Host::read` per `CHUNK` bytes and `feed`'s per byte; `buf` makes a 16 KiB frame, so stack probes.
open fn count_fd(fd: Fd, c: &mut Counter) -> (r: Result<(), WcError>, ghost got: Seq<u8>) with Host + div
    requires c.invariant()                          // a private fn takes `Counter` unpacked
    ensures c.invariant() && c.seen() == old(c).seen() ++ got
{
    // No `?`: paired with a `ghost` tuple result, `?` is `error[try-ghost-result]`.
    let mut buf = [0u8; CHUNK];
    let ghost mut got = Seq::empty();
    'read: loop                                     // no measure: a file need not end, so the loop is `div`
        invariant c.invariant()
        invariant fed: c.seen() == old(c).seen() ++ got
    {
        let n = match Host::read(fd, &mut buf) {
            Ok(n) => n,
            Err(e) => return (Err(WcError::Read(e)), ghost got),
        };
        if n == 0 { return (Ok(()), ghost got); }
        if n as u64 > u64::MAX - c.counts().bytes { return (Err(WcError::TooLarge), ghost got); }
        c.feed(&buf[..n]);
        ghost got = got ++ buf.view()[..n];
    }
}

/// Counts the file at `path`, closing it on every exit.
open fn count_file(path: &[u8]) -> Result<Counts, WcError> with Host + div {
    let fd = Host::open(path).map_err(WcError::Open)?;
    defer { Host::close(fd); }
    let mut c = Counter::new();
    let (r, ghost _) = count_fd(fd, &mut c);
    r?;
    Ok(c.counts())
}

/// One count's text: a space, then its decimal digits right-aligned in 7 columns (BSD `wc`'s `" %7ju"`).
ghost fn cell(on: bool, n: Nat) -> Seq<u8> {
    if on { b" ".view() ++ fmt::pad_left(fmt::dec(n), 7) } else { Seq::empty() }
}

/// One row: the selected counts, then a space and the name unless it is empty, then a newline.
ghost fn row_text(m: Mode, lines: Nat, words: Nat, bytes: Nat, name: Seq<u8>) -> Seq<u8> {
    let named = if name.len() > 0 { b" ".view() ++ name } else { Seq::empty() };
    cell(m.lines, lines) ++ cell(m.words, words) ++ cell(m.bytes, bytes) ++ named ++ b"\n".view()
}

/// Formats the selected counts of `k` into `line`. A count takes at most 21 bytes, so 64 suffice.
/// Up to three decimal conversions; no allocation.
fn render(k: Counts, m: Mode, line: &mut FmtBuf<64>) -> (r: Result<(), FmtError>)
    requires line.len() == 0
    ensures r.is_ok() && line.view() == cell(m.lines, k.lines) ++ cell(m.words, k.words) ++ cell(m.bytes, k.bytes)
{
    if m.lines { line.write_fmt(f" {k.lines:7}")?; }
    if m.words { line.write_fmt(f" {k.words:7}")?; }
    if m.bytes { line.write_fmt(f" {k.bytes:7}")?; }
    Ok(())
}

/// Writes all of `bytes` to `fd`, retrying short writes.
open fn write_all(fd: Fd, bytes: &[u8]) -> Result<(), WcError> with Host {
    let mut rest = bytes;
    while rest.len() > 0
        decreases rest.len()
    {
        match Host::write(fd, rest) {
            Ok(0) => return Err(WcError::ShortWrite),
            Ok(n) => rest = &rest[n..],
            Err(e) => return Err(WcError::Write(e)),
        }
    }
    Ok(())
}

/// Prints the row of `k`. A refused write performs `Fail`: this is `?` in a function that returns `()`.
/// Cost of `render`, then two `Host::write`s, or four with a name, when none is short; no allocation.
open fn print_row(k: Counts, m: Mode, name: &[u8]) with Host + Fail<WcError> {
    let mut line: FmtBuf<64> = FmtBuf::new();
    let Ok(()) = render(k, m, &mut line) else { unreachable() };
    write_all(io::STDOUT, line.as_bytes())?;
    if name.len() > 0 {
        write_all(io::STDOUT, b" ")?;
        write_all(io::STDOUT, name)?;
    }
    write_all(io::STDOUT, b"\n")?;
}

/// Tells standard error why `name` was not counted. A failed report is ignored: the status says it too.
fn complain(name: &[u8], e: WcError) with Host {
    let why: &[u8] = match e {
        Open(_) => b": cannot open\n",
        Read(_) | TooLarge => b": cannot read\n",
        Write(_) | ShortWrite => b": cannot write\n",
    };
    let _ = write_all(io::STDERR, b"wc: ");
    let _ = write_all(io::STDERR, name);
    let _ = write_all(io::STDERR, why);
}

/// Whether argument `a` escapes the flag trap: it is no flag, or `-` followed only by `l`, `w` and `c`.
pub open fn flag_ok(a: &[u8]) -> bool {
    a.len() < 2 || a[0] != b'-' || forall j in 1..a.len() { a[j] == b'l' || a[j] == b'w' || a[j] == b'c' }
}

/// `wc` on `args` (`args[0]` names the program): a row per file operand, or one for standard input when there is
/// none. Returns the exit status, 1 when an input was not counted. Traps on a malformed flag; see `ok_if`.
/// Per input, `count_file`'s and `print_row`'s work; one `Vec` push per file operand.
pub open fn run(args: &[&[u8]]) -> (status: u8) with Wc
    ok_if forall i in 1..args.len() { flag_ok(args[i]) }
    ensures status <= 1
{
    let mut mode = Mode::NONE;
    let mut files = Vec::new();
    for i in 1..args.len() {
        let a = args[i];
        if a.len() < 2 || a[0] != b'-' { files.push(a); continue; }
        for j in 1..a.len() {
            match a[j] {
                b'l' => mode.lines = true,
                b'w' => mode.words = true,
                b'c' => mode.bytes = true,
                _ => trap(TrapKind::Abort(USAGE)),
            }
        }
    }
    if mode == Mode::NONE { mode = Mode::ALL; }
    if files.len() == 0 {
        let mut c = Counter::new();
        let (r, ghost _) = count_fd(io::STDIN, &mut c);
        return match r {
            Ok(()) => { print_row(c.counts(), mode, b""); 0 }
            Err(e) => { complain(b"-", e); 1 }
        };
    }
    let mut status = 0;
    for i in 0..files.len()
        invariant status <= 1
    {
        match count_file(files[i]) {
            Ok(k) => print_row(k, mode, files[i]),
            Err(e) => { complain(files[i], e); status = 1; }
        }
    }
    status
}

/// The entry point (`std::os::rt::_start` wraps it with the static `World` and `Alloc` handlers):
/// `run` against the real file system; a refused write to standard output ends it with status 1.
/// Same work as `run`; after `inst`, each `Host` operation is a direct call of its system call.
pub fn main() -> u8 with World + Alloc + div + trap {
    let args: Vec<&[u8]> = os::args().collect();
    handle run(&args) with {
        Host::open(path) => resume os::open(path),
        Host::read(fd, buf) => resume io::read(fd, buf),
        Host::write(fd, bytes) => resume io::write(fd, bytes),
        Host::close(fd) => { let _ = os::close(fd); resume }
        Fail::fail(_) => 1,
    }
}

/// A scripted host: every file holds `input` and the first read starts at `start`; a read returns the next bytes,
/// as many as fit; a write is taken whole and recorded if it goes to standard output; `Fail` ends the run.
pub ghost struct Script {
    pub input: Seq<u8>,
    pub start: Nat,
}

/// What a scripted run returned, and what it wrote to standard output.
pub ghost struct Run<R> {
    pub value: R,
    pub out: Seq<u8>,
}

impl Script {
    /// Runs `body`, answering `Host` from the script and recording standard output; other effects pass through.
    /// (`impl` of a `ghost struct` is already a ghost context; `effect E` excludes `div` and `trap`,.)
    pub open(pub) fn observe<R, effect E, F: FnOnce() -> R with Host + Fail<WcError> + E + div + trap>(self, body: F)
        -> Run<Result<R, WcError>> with E + div + trap
        requires self.start <= self.input.len()
    {
        let mut pos = self.start;
        let mut out = Seq::empty();
        let value = handle Ok(body()) invariant pos <= self.input.len() with {
            Host::open(_) => { pos = 0; resume Ok(Fd::from_raw(3)) }
            Host::read(_, buf) => {
                let n = usize::narrow(Nat::min(buf.len(), self.input.len() - pos));
                for i in 0..n { buf[i] = self.input[pos + i]; }
                pos += n;
                resume Ok(n)
            }
            Host::write(fd, bytes) => { if fd == io::STDOUT { out = out ++ bytes.view(); } resume Ok(bytes.len()) }
            Host::close(_) => resume,
            Fail::fail(e) => Err(e),
        };
        Run { value, out }
    }
}

/// The read loop over a scripted run from `pos`: it reads the rest of the input, in order, and ends `Ok`.
/// `count_fd::'read` takes `count_fd`'s params (`fd`, `c`), the `old(c)` snapshot read by `'read`'s invariant, then
/// loop-assigned locals (`buf`, `got`) in declaration order.
law read_loop(input: Seq<u8>, pos: Nat, fd: Fd, c: Counter, old_c: Counter, buf: [u8; CHUNK], got: Seq<u8>)
    requires pos <= input.len() && c.invariant() && old_c.invariant() && c.seen() == old_c.seen() ++ got
    requires c.seen().len() + (input.len() - pos) <= u64::MAX
    ensures forall o: _ {
        Host::script(input, pos).observe(|| count_fd::'read(fd, c, old_c, buf, got)) returns o
            ==> match o.value { Ok((r, g, _)) => r == Ok(()) && g == got ++ input[pos..], Err(_) => false }
    }
    decreases input.len() - pos
{
    by crush([count_fd, Host::script, Script::observe])
}

/// The program's output over a scripted run, for every `Alloc` handler: one file operand and no flag give status 0
/// and one row.
pub law one_file(prog: &[u8], name: &[u8], input: Seq<u8>) with Alloc
    requires operand: name.len() > 0 && name[0] != b'-'
    requires fits: input.len() <= u64::MAX
    ensures forall o: _ {
        Host::script(input, 0).observe(|| run(&[prog, name])) returns o
            ==> o.value == Ok(0)
                && o.out == row_text(Mode::ALL, lines_of(input), words_of(input), input.len(), name.view())
    }
{
    let c0 = Counter::new();
    read_loop(input, 0, Fd::from_raw(3), c0, c0, [0u8; CHUNK], Seq::empty());
    by crush([run, count_file, print_row, write_all, Host::script, Script::observe])
}

/// Release trace property over `main::model` (`MainModel`): a clean exit writes nothing
/// to standard error.
pub law quiet_on_success(w: ExeWorld)
    ensures forall t: ExeTrace { main::model.returns_with(w, t, 0) ==> t.written(io::STDERR) == Seq::empty() }
    by crush([main::body, run]);
