//! Two userland extensions in the settled syntax; in a workspace they are the crates `lia_tac` and `my_opts`.
//! `lia` decides linear integer arithmetic by reflection over `door::`.
//! `MulPow2` is a MIR pass that turns a wrapping multiply by a power of two into a shift and cites a `#[rule]` law per
//! rewrite. Names in `door::term`, `ir` and std that the tree does not define
//! are illustrative.
#![auto(std::spec::seq, std::num)]

use door::{Goal, Prover, Quote, Reflect, TacFail, TacResult, TermId, reflect};
use door::term::{self, Known, TermView};
use ir::{FunArena, Inst, MachIfaces, Opnd, Pass, PassErr, PassRow, SimWitness, Tree, W};
use ir::mir::{MirD, MirMir, MirOp};
use pcb::Sim;
use std::effect::Steps;
use tactics::{bv, crush, first, induction, then};
use tactics_api::rule;

// 1. `lia` by reflection ---------------------------------------------------------------------------------------

/// A node of a reified goal. Children precede their parents; every reader checks that and recurses on the index.
#[derive(Copy, Eq, Quote)]
pub enum Node {
    Tt,                     // `true`: the conjunction of no hypotheses
    Atom(u32),              // a subterm `lia` does not read: `env[i]`
    Lit(i64),               // a literal outside `i64` stays an atom
    Add(u32, u32),
    Sub(u32, u32),
    Scale(i64, u32),        // a literal times a term, the literal on the left as in the goal
    Le(u32, u32),
    Lt(u32, u32),
    And(u32, u32),
}

/// A reified goal: formula `hyps` implies formula `goal`, over `atoms` atoms. Its map is an `ir::Tree` (quoting to
/// `pcb::Tree`), since the kernel reads it.
#[derive(Eq, Quote)]
pub struct Problem { pub nodes: Tree<u32, Node>, pub hyps: u32, pub goal: u32, pub atoms: u32 }

/// A Farkas certificate: a multiplier per row of `all_rows`, in order; a missing one is 0.
#[derive(Eq, Quote)]
pub struct Farkas { pub mults: Vec<u64> }

/// A linear form `coefs · env + konst`, dense over the atoms. Only the kernel builds these.
pub ghost struct Lin { pub coefs: Seq<Int>, pub konst: Int }

// Everything `Lia::check` and `Lia::denote` reach is `pub open(pub)` over `pub` fields: the kernel unfolds it at each
// `by lia` site, in any crate, and an open ghost fn's body is its contract.
// Hold: the map is a `Tree` and lists are read front to back, except `env[a]` and `.set(a, 1)`,
// which walk `a` cells.

/// The value of term node `i`; unfolded on a reified goal, the goal's own subterm.
pub open(pub) ghost fn term(p: &Problem, i: u32, env: &Seq<Int>) -> Int
    decreases i
{
    match p.nodes.get(i).copied() {
        Some(Node::Atom(a)) => if a < env.len() { env[a] } else { 0 },
        Some(Node::Lit(k)) => k,
        Some(Node::Add(x, y)) if x < i && y < i => term(p, x, env) + term(p, y, env),
        Some(Node::Sub(x, y)) if x < i && y < i => term(p, x, env) - term(p, y, env),
        Some(Node::Scale(k, x)) if x < i => k * term(p, x, env),
        _ => 0,
    }
}

/// The truth of formula node `i`.
pub open(pub) ghost fn form(p: &Problem, i: u32, env: &Seq<Int>) -> bool
    decreases i
{
    match p.nodes.get(i).copied() {
        Some(Node::Tt) => true,
        Some(Node::Le(x, y)) => term(p, x, env) <= term(p, y, env),
        Some(Node::Lt(x, y)) => term(p, x, env) < term(p, y, env),
        Some(Node::And(x, y)) if x < i && y < i => form(p, x, env) && form(p, y, env),
        _ => false,
    }
}

/// `u + k * v`, entry by entry.
pub open(pub) ghost fn zip_add(u: Seq<Int>, k: Int, v: Seq<Int>) -> Seq<Int>
    decreases u.len()
{
    if u.len() == 0 || v.len() == 0 { u } else { Seq::from([u[0] + k * v[0]]) ++ zip_add(u[1..], k, v[1..]) }
}

/// `u + k * v + c` on forms.
pub open(pub) ghost fn axpy(u: Lin, k: Int, v: Lin, c: Int) -> Lin {
    Lin { coefs: zip_add(u.coefs, k, v.coefs), konst: u.konst + k * v.konst + c }
}

/// Term node `i` as a linear form over `n` atoms.
pub open(pub) ghost fn lin(p: &Problem, i: u32, n: Nat) -> Lin
    decreases i
{
    let zero = Lin { coefs: Seq::filled(n, 0), konst: 0 };
    match p.nodes.get(i).copied() {
        Some(Node::Atom(a)) if a < n => Lin { coefs: Seq::filled(n, 0).set(a, 1), ..zero },
        Some(Node::Lit(k)) => Lin { konst: k, ..zero },
        Some(Node::Add(x, y)) if x < i && y < i => axpy(lin(p, x, n), 1, lin(p, y, n), 0),
        Some(Node::Sub(x, y)) if x < i && y < i => axpy(lin(p, x, n), -1, lin(p, y, n), 0),
        Some(Node::Scale(k, x)) if x < i => axpy(zero, k, lin(p, x, n), 0),
        _ => zero,
    }
}

/// The rows (each `coefs · env + konst <= 0`) that formula `i` asserts; with `negate`, that its negation asserts.
pub open(pub) ghost fn rows(p: &Problem, i: u32, negate: bool) -> Seq<Lin>
    decreases i
{
    let (l, r, c) = match (p.nodes.get(i).copied(), negate) {
        (Some(Node::And(x, y)), false) if x < i && y < i => return rows(p, x, false) ++ rows(p, y, false),
        (Some(Node::Le(x, y)), false) => (x, y, 0),         // x - y <= 0
        (Some(Node::Lt(x, y)), false) => (x, y, 1),         // x - y + 1 <= 0, over the integers
        (Some(Node::Le(x, y)), true) => (y, x, 1),          // !(x <= y): y - x + 1 <= 0
        (Some(Node::Lt(x, y)), true) => (y, x, 0),          // !(x < y): y - x <= 0
        _ => return Seq::empty(),
    };
    Seq::from([axpy(lin(p, l, p.atoms), -1, lin(p, r, p.atoms), c)])
}

/// Every row: the hypotheses', then the negated target's.
pub open(pub) ghost fn all_rows(d: &Problem) -> Seq<Lin> { rows(d, d.hyps, false) ++ rows(d, d.goal, true) }

/// `ms[0] * rs[0] + ms[1] * rs[1] + ..`, as far as the shorter list goes.
pub open(pub) ghost fn combine(rs: Seq<Lin>, ms: Seq<u64>, n: Nat) -> Lin
    decreases rs.len()
{
    match (rs.first(), ms.first()) {
        (Some(r), Some(m)) => axpy(combine(rs[1..], ms[1..], n), m, r, 0),
        _ => Lin { coefs: Seq::filled(n, 0), konst: 0 },
    }
}

/// `cs · env`. Only this module's laws unfold it, so it stays private (module-open by default).
ghost fn dot(cs: Seq<Int>, env: Seq<Int>) -> Int
    decreases cs.len()
{
    if cs.len() == 0 || env.len() == 0 { 0 } else { cs[0] * env[0] + dot(cs[1..], env[1..]) }
}

law dot_zeros(n: Nat, env: Seq<Int>)
    ensures dot(Seq::filled(n, 0), env) == 0
    by then(induction(n), crush([dot]));

law dot_unit(a: Nat, env: Seq<Int>)
    requires a < env.len()
    ensures dot(Seq::filled(env.len(), 0).set(a, 1), env) == env[a]
    by then(induction(env), crush([dot]));              // `induction` generalizes `a`

law dot_zip_add(u: Seq<Int>, k: Int, v: Seq<Int>, env: Seq<Int>)
    requires u.len() == env.len() && v.len() == env.len()
    ensures zip_add(u, k, v).len() == env.len() && dot(zip_add(u, k, v), env) == dot(u, env) + k * dot(v, env)
    // The step `(u0 + k * v0) * e0 == u0 * e0 + k * (v0 * e0)` multiplies unknowns, which `lia` cannot read, and
    // there is no `ring` tactic: no tactic closes it unless the ring laws are named.
    by then(induction(env), crush([zip_add, dot, Int::add_mul, Int::mul_assoc, Int::mul_add]));

law lin_sound(p: Problem, i: u32, env: Seq<Int>)
    requires env.len() == p.atoms
    ensures {
        let l = lin(&p, i, p.atoms);
        l.coefs.len() == env.len() && dot(l.coefs, env) + l.konst == term(&p, i, &env)
    }
    decreases i
{
    match p.nodes.get(i).copied() {
        Some(Node::Add(x, y)) | Some(Node::Sub(x, y)) if x < i && y < i => {
            lin_sound(p, x, env);                       // the induction hypothesis, at each child
            lin_sound(p, y, env);
            by crush([lin, term, axpy, dot_zip_add])
        }
        Some(Node::Scale(_, x)) if x < i => {
            lin_sound(p, x, env);
            by crush([lin, term, axpy, dot_zip_add, dot_zeros, Int::mul_add])   // `k * (d + c)`: a named ring law
        }
        Some(Node::Atom(a)) if a < p.atoms => by crush([lin, term, dot_unit]),
        _ => by crush([lin, term, dot_zeros]),          // literals, and every shape both functions read as 0
    }
}

law rows_sound(p: Problem, i: u32, negate: bool, env: Seq<Int>)
    requires env.len() == p.atoms && form(&p, i, &env) != negate
    ensures forall r in rows(&p, i, negate) { r.coefs.len() == env.len() && dot(r.coefs, env) + r.konst <= 0 }
    decreases i
{
    match p.nodes.get(i).copied() {
        Some(Node::And(x, y)) if x < i && y < i && !negate => {
            rows_sound(p, x, false, env);
            rows_sound(p, y, false, env);
            by crush([rows, form])
        }
        Some(Node::Le(x, y)) | Some(Node::Lt(x, y)) => {
            lin_sound(p, x, env);
            lin_sound(p, y, env);
            by crush([rows, form, axpy, dot_zip_add])
        }
        _ => by crush([rows]),                          // no rows
    }
}

law combine_sound(rs: Seq<Lin>, ms: Seq<u64>, n: Nat, env: Seq<Int>)
    requires env.len() == n && forall r in rs { r.coefs.len() == n && dot(r.coefs, env) + r.konst <= 0 }
    ensures { let s = combine(rs, ms, n); s.coefs.len() == n && dot(s.coefs, env) + s.konst <= 0 }
    // The step `m * (d + k) <= 0` from `m >= 0` and `d + k <= 0` multiplies unknowns, so no tactic
    // finds it unprompted, and the ring and sign laws are named.
    by then(induction(rs), crush([combine, axpy, dot_zip_add, dot_zeros, Int::mul_add,
        Int::mul_nonpos_of_nonneg_of_nonpos]));

/// `lia`'s reflective half: the data, the certificate, their meaning, the `open(pub) ghost fn` checker and its
/// soundness.
pub struct Lia;

impl Reflect for Lia {
    type Data = Problem;
    type Cert = Farkas;
    ghost type Env = Seq<Int>;

    /// With one value per atom, the hypotheses imply the target.
    open(pub) ghost fn denote(d: &Problem, env: &Seq<Int>) -> Prop {
        env.len() == d.atoms ==> form(d, d.hyps, env) ==> form(d, d.goal, env)
    }

    /// The rows, combined by `c`, cancel every atom and leave `k <= 0` with `k > 0`.
    /// In the kernel, `(rows + nodes) * atoms` list steps, and a `Tree` lookup per node visit.
    open(pub) ghost fn check(d: &Problem, c: &Farkas) -> bool {
        let s = combine(all_rows(d), c.mults.view(), d.atoms);
        s.coefs == Seq::filled(d.atoms, 0) && s.konst > 0
    }

    law sound(d, c, env) {
        if env.len() == d.atoms && form(&d, d.hyps, &env) && !form(&d, d.goal, &env) {
            rows_sound(d, d.hyps, false, env);            // each hypothesis row holds
            rows_sound(d, d.goal, true, env);             // so does the negated target's
            combine_sound(all_rows(&d), c.mults.view(), d.atoms, env);
            by crush([ok, Lia::check, all_rows, dot_zeros])   // `ok` is `Reflect::sound`'s `requires` label
        } else {
            by crush([Lia::denote])                       // an antecedent fails, or the target holds
        }
    }
}

/// The arena `lia` fills while it reifies; a node's children are added before it.
struct Builder { nodes: Tree<u32, Node>, atoms: Vec<TermId> }

impl Builder {
    fn node(&mut self, n: Node) -> u32 {
        let i = u32::narrow(self.nodes.len());
        self.nodes.insert(i, n);
        i
    }

    /// Equal subterms are one atom: terms are hash-consed, so `TermId` equality is term equality.
    fn atom(&mut self, t: TermId) -> u32 {
        let a = match self.atoms.iter().position(|&x| x == t) {
            Some(j) => j,
            None => { self.atoms.push(t); self.atoms.len() - 1 }
        };
        self.node(Node::Atom(u32::narrow(a)))
    }
}

/// Reifies an `Int` term: `+`, `-`, `i64` literals and `literal * term`; any other subterm is an atom. `x * 2` is
/// one too: `term` must give back the goal's own term, and `Scale` reads `2 * x`.
fn reify_term(t: TermId, b: &mut Builder) -> u32 {
    Steps::tick(1);
    let node = match term::view(t) {
        TermView::Op2(Known::IntAdd, x, y) => Node::Add(reify_term(x, b), reify_term(y, b)),
        TermView::Op2(Known::IntSub, x, y) => Node::Sub(reify_term(x, b), reify_term(y, b)),
        TermView::Op2(Known::IntMul, x, y) => match term::int_lit(x) {
            Some(k) => Node::Scale(k, reify_term(y, b)),
            None => return b.atom(t),
        },
        _ => match term::int_lit(t) { Some(k) => Node::Lit(k), None => return b.atom(t) },
    };
    b.node(node)
}

/// Reifies a `bool` formula: `<=` and `<` over `Int`, and `&&`. Two words compared with no arithmetic between them
/// elaborate to `UInt64.le`, not `Int.le`, and are not read.
fn reify_form(t: TermId, b: &mut Builder) -> Option<u32> {
    let node = match term::view(t) {
        TermView::Op2(Known::IntLe, x, y) => Node::Le(reify_term(x, b), reify_term(y, b)),
        TermView::Op2(Known::IntLt, x, y) => Node::Lt(reify_term(x, b), reify_term(y, b)),
        TermView::Op2(Known::BoolAnd, x, y) => Node::And(reify_form(x, b)?, reify_form(y, b)?),
        _ => return None,
    };
    Some(b.node(node))
}

/// `s * a + t * b`, or `None` once it leaves `i64`. The search gives up rather than trap: a trap aborts the worker.
fn lin2(s: i64, a: i64, t: i64, b: i64) -> Option<i64> { s.checked_mul(a)?.checked_add(t.checked_mul(b)?) }

/// A row of the native search, `coefs · atoms + konst <= 0`, and the multipliers that derive it from `all_rows`.
struct SRow { coefs: Vec<i64>, konst: i64, mults: Vec<i64> }

/// `s * x + t * y + c`, entry by entry in checked `i64`.
fn mix(x: &SRow, s: i64, y: &SRow, t: i64, c: i64) -> Option<SRow> {
    let each = |a: &Vec<i64>, b: &Vec<i64>| -> Option<Vec<i64>> {
        a.iter().zip(b.iter()).map(|(p, q)| lin2(s, *p, t, *q)).collect()
    };
    let (coefs, mults) = (each(&x.coefs, &y.coefs)?, each(&x.mults, &y.mults)?);
    Some(SRow { coefs, konst: lin2(s, x.konst, t, y.konst)?.checked_add(c)?, mults })
}

/// Term node `i` as a checked `i64` form over `n` atoms for the untrusted search (`None` if a coefficient overflows).
fn search_lin(p: &Problem, i: u32, n: usize) -> Option<SRow> {
    Steps::tick(1);
    let zero = || SRow { coefs: Vec::filled(n, 0), konst: 0, mults: Vec::new() };
    match p.nodes.get(i).copied() {
        Some(Node::Atom(a)) if (a as usize) < n => {
            let mut r = zero();
            r.coefs[a as usize] = 1;
            Some(r)
        }
        Some(Node::Lit(k)) => Some(SRow { konst: k, ..zero() }),
        Some(Node::Add(x, y)) if x < i && y < i => mix(&search_lin(p, x, n)?, 1, &search_lin(p, y, n)?, 1, 0),
        Some(Node::Sub(x, y)) if x < i && y < i => mix(&search_lin(p, x, n)?, 1, &search_lin(p, y, n)?, -1, 0),
        Some(Node::Scale(k, x)) if x < i => mix(&zero(), 0, &search_lin(p, x, n)?, k, 0),
        _ => Some(zero()),
    }
}

/// Appends the checked `i64` search rows of formula `i` (or its negation when `negate` holds).
fn collect_rows(p: &Problem, i: u32, negate: bool, n: usize, out: &mut Vec<SRow>) -> Option<()> {
    Steps::tick(1);
    let (l, r, c) = match (p.nodes.get(i).copied(), negate) {
        (Some(Node::And(x, y)), false) if x < i && y < i => {
            collect_rows(p, x, false, n, out)?;
            return collect_rows(p, y, false, n, out);
        }
        (Some(Node::Le(x, y)), false) => (x, y, 0),
        (Some(Node::Lt(x, y)), false) => (x, y, 1),
        (Some(Node::Le(x, y)), true) => (y, x, 1),
        (Some(Node::Lt(x, y)), true) => (y, x, 0),
        _ => return Some(()),
    };
    out.push(mix(&search_lin(p, l, n)?, 1, &search_lin(p, r, n)?, -1, c)?);
    Some(())
}

/// Builds the initial search rows natively over `Problem`; the kernel checks the resulting `Farkas` certificate
/// directly against `Lia::check`.
fn build_rows(p: &Problem) -> Option<Vec<SRow>> {
    let n = p.atoms as usize;
    let mut out = Vec::new();
    collect_rows(p, p.hyps, false, n, &mut out)?;
    collect_rows(p, p.goal, true, n, &mut out)?;
    Some(out)
}

/// Fourier-Motzkin elimination, each row tracking its multipliers; `None` unless a row `0 + k <= 0` with `k > 0`
/// appears. Worst case doubly exponential in the atoms; each combination ticks `Steps`, whose budget bounds it.
fn farkas(mut rows: Vec<SRow>, atoms: usize) -> Option<Farkas> {
    let m = rows.len();
    for j in 0..m {
        rows[j].mults = Vec::filled(m, 0);
        rows[j].mults[j] = 1;
    }
    for a in 0..atoms {
        let (pos, rest): (Vec<SRow>, Vec<SRow>) = rows.into_iter().partition(|r| r.coefs[a] > 0);
        let (neg, mut next): (Vec<SRow>, Vec<SRow>) = rest.into_iter().partition(|r| r.coefs[a] < 0);
        for x in &pos {
            for y in &neg {
                Steps::tick(1);
                next.push(mix(x, y.coefs[a].checked_neg()?, y, x.coefs[a], 0)?);  // atom `a` cancels
            }
        }
        rows = next;
    }
    let win = rows.iter().find(|r| r.konst > 0)?;
    Some(Farkas { mults: win.mults.iter().map(|m| m.cast_unsigned()).collect() }) // each is `>= 0`
}

/// Linear integer arithmetic over atoms: the goal's `<=` and `<` facts over `+`, `-`
/// and literal products, with its target negated, sum to `0 < 0`. No contract: the kernel checks whatever it returns.
/// The native search dominates; the kernel evaluates `Lia::check` once.
#[tactic]
pub fn lia(g: &Goal) -> TacResult with Prover {
    let mut b = Builder { nodes: Tree::new(), atoms: Vec::new() };
    let mut used = Vec::new();                                  // the hypotheses `hyps` conjoins, in order
    let mut hyps = b.node(Node::Tt);
    for h in g.hyps() {
        if let Some(t) = term::bool_fact(h.ty) && let Some(i) = reify_form(t, &mut b) {
            hyps = b.node(Node::And(hyps, i));
            used.push(h.fvar);
        }
    }
    let target = term::bool_fact(g.target()).ok_or(TacFail::Shape("the target is not a `bool` fact"))?;
    let goal = reify_form(target, &mut b).ok_or(TacFail::Shape("the target is not `<=` or `<` over `Int`"))?;
    let prob = Problem { nodes: b.nodes, hyps, goal, atoms: u32::narrow(b.atoms.len()) };
    let rows = build_rows(&prob).ok_or(TacFail::Shape("a coefficient leaves `i64`"))?;
    let cert = farkas(rows, b.atoms.len()).ok_or(TacFail::NoCertificate)?;
    reflect::close::<Lia>(g, &prob, &cert, &b.atoms, &used)
}

// Users of `lia`. `cap - base` is exact, so both comparisons are over `Int`; `base <= cap` alone would
// compare words, and `lia` would skip it.
law window_fits(base: u64, len: u64, cap: u64)
    requires len <= cap - base
    ensures base + len <= cap
    by lia;

/// `lia` meets a word comparison it does not read and fails as a value, so `first` goes on to `bv`.
law low_bits(x: u64) ensures (x & 7) <= 7 by first([lia, bv]);

// 2. `MulPow2`, a MIR pass -------------------------------------------------------------------------------------

/// Target value extension operation: lowered to `CoreOp::Ext(hash(ctz64_def))`.
pub open(pub) ghost fn ctz64_def(x: u64) -> u32 { x.trailing_zeros() }
#[ext_op(ctz64_def)]
pub fn ctz64(x: u64) -> (n: u32) ensures n == ctz64_def(x);

/// `(1 << k) * x == x << k` on words: the operand order that std's `mul_pow2_is_shl` (`x * (1 << k)`) leaves out.
#[rule]
pub law pow2_mul_is_shl(x: u64, k: u32)
    requires k < 64
    ensures (1u64 << k).wrapping_mul(x) == x << k      // `<<` keeps its fixed-width word reading in laws
    by bv;

/// The exponent of `k` if `k` is a power of two. Four instructions (`sub`, `tst`, `rbit`, `clz`); no check after proof.
pub fn pow2_exponent(k: u64) -> (r: Option<u32>)
    ensures match r {
        Some(s) => s < 64 && k == 1u64 << s,
        None => !k.is_power_of_two(),
    }
    by crush([ctz64_def, u64::is_power_of_two, std::num::shl_trailing_zeros_of_pow2])
{
    if k != 0 && (k & (k - 1)) == 0 { Some(ctz64(k)) } else { None }   // `k != 0` guards `k - 1`
}

/// Rewrites a wrapping 64-bit multiply by a power-of-two literal into a left shift. A checked multiply is another
/// op (`MirOp::MulChk`), whose overflow test a shift would lose, so it is left alone.
pub struct MulPow2;

impl Pass<MirD, MirD> for MulPow2 {
    type C = Sim<MirMir>;

    /// One visit per instruction.
    fn run(&self, f: &FunArena<MirD>, _ifaces: &MachIfaces) -> Result<(FunArena<MirD>, SimWitness), PassErr>
        with PassRow
    {
        let mut out = f.clone();
        let mut w = SimWitness::identity(f);                  // each untouched instruction is its own source node
        for pt in f.points() {
            Steps::tick(1);
            let Inst::Op(MirOp::Mul(W::W64), args) = f.inst(pt) else { continue };
            let (x, k, cite) = match args.as_slice() {
                [x, Opnd::Lit(k)] => (*x, *k, law_ref(std::num::mul_pow2_is_shl)),
                [Opnd::Lit(k), x] => (*x, *k, law_ref(pow2_mul_is_shl)),
                _ => continue,
            };
            let Some(s) = pow2_exponent(k) else { continue };
            out.set(pt, Inst::Op(MirOp::Shl(W::W64), Vec::from([x, Opnd::Lit(s as u64)])));
            w.rule(pt, cite);
        }
        Ok((out, w))
    }
}

// Registration is the manifest's: `--check` resolves each path to its `Pass<A, B>`
// and checks dialect adjacency, and `tlc show --pipeline` prints the resolved pipeline. A witness the checker refuses
// drops the pass for that function.
//
//     [pipeline]
//     mir = ["compiler::opt::ConstFold", "my_opts::MulPow2", "compiler::opt::Dce"]
//     on_uncertified = "drop-pass"
