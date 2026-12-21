//! Single-function executable IR mirrors (`FunArena<D>`, `Block<D>`, `Inst<D>`, `Opnd<D>`,
//! `Edge<D>`, `Term<D>`, and Core `FunSpec` mirrors) (`ir/fun.tl`).
//!
//! Hand-written executable mirrors of `pcb/blk/syntax.tl` and `pcb/spec.tl`:
//! - Every mirror carries `#[derive(Quote)]` + `#[quote_of(pcb::..)]` matching the exact field
//!   order and variant shape of its `pcb` ghost counterpart so `derive/quote.tl` verifies 1-to-1
//!   structural fidelity and emits kernel literals (`Tree`, `Radix`, unnested `CoreExprs`).
//! - `Opnd<D>` implements conditional `Copy` when `D::ValX: Copy` (so machine dialects such as
//!   `MirD` copy operands inline in slice matches like `let &[x, Opnd::Lit(k)] = args.as_slice()`).
//! - `FunArena<D>` exposes `points()`, `inst(pt)`, `set(pt, inst)`, `block(id)`, `site_of(pt)`,
//!   and `pt_of_site(site)` for ergonomic pass authoring (`MulPow2`).

use crate::dialect::{
    BitSet, ClauseName, CoreOp, Dialect, ExtRef, ExternId, FunId, OpKey, Pt, Radix, SpecSpan,
    TrapCode, Tree, TyShape, Val, tree_entries_sorted,
};
use derive::copy::derive;
use derive::quote::quote_of;
use door::api::Quote;
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u32, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::trap::unreachable;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::default::Default;
use std::hash::Hash;
use std::mem::replace;
use tactics_api::attrs::simp;

// ---- Closed-Block Operands, Callees, Instructions, Edges, Terminators, Blocks -----------------------

/// Executable mirror of `pcb::blk::syntax::Opnd<D>`.
///
/// Omits an explicit `impl Drop` so structural `Opnd<D>::Drop == D::ValX::Drop` applies
/// automatically while permitting conditional `impl Copy where D::ValX: Copy`.
#[derive(Clone, Eq, Quote)]
#[quote_of(pcb::blk::syntax::Opnd)]
pub enum Opnd<D: Dialect> {
    /// Block parameter index `k` (`0 <= k < block.params.len()`).
    Param(u32),
    /// Earlier instruction output slot `k` within the current block's flattened outputs.
    Res(u32),
    /// Inline dialect value literal (`wf` forbids literal tokens in Core).
    Lit(D::ValX),
}

impl<D: Dialect> Copy for Opnd<D> where D::ValX: Copy {
    open(pub) fn copy(&self) -> (r: Opnd<D>)
        ensures r == *self
    {
        match self {
            Opnd::Param(k) => Opnd::Param(*k),
            Opnd::Res(k) => Opnd::Res(*k),
            Opnd::Lit(v) => Opnd::Lit(Copy::copy(v)),
        }
    }
}

impl<D: Dialect> Opnd<D> {
    /// Whether `self` is a block parameter operand `Opnd::Param(_)`.
    pub open(pub) fn is_param(&self) -> bool {
        match self {
            Opnd::Param(_) => true,
            _ => false,
        }
    }

    /// Whether `self` is a block-local result operand `Opnd::Res(_)`.
    pub open(pub) fn is_res(&self) -> bool {
        match self {
            Opnd::Res(_) => true,
            _ => false,
        }
    }

    /// Whether `self` is an inline literal `Opnd::Lit(_)`.
    pub open(pub) fn is_lit(&self) -> bool {
        match self {
            Opnd::Lit(_) => true,
            _ => false,
        }
    }

    /// Borrows the inline literal value when `self` is `Opnd::Lit(v)`.
    pub open(pub) fn as_lit(&self) -> Option<&D::ValX> {
        match self {
            Opnd::Lit(v) => Option::Some(v),
            _ => Option::None,
        }
    }
}

/// Executable mirror of `pcb::blk::syntax::Callee`.
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::blk::syntax::Callee)]
pub enum Callee {
    /// Direct call to an internal function in `ProgArena.funs`.
    Direct(FunId),
    /// Call to an imported foreign or syscall entry in `ProgArena.externs`.
    Extern(ExternId),
}

impl Callee {
    /// Returns the internal `FunId` when `self` is `Callee::Direct(fid)`.
    pub open(pub) fn as_direct(self) -> Option<FunId> {
        match self {
            Callee::Direct(fid) => Option::Some(fid),
            Callee::Extern(_) => Option::None,
        }
    }

    /// Returns the imported `ExternId` when `self` is `Callee::Extern(eid)`.
    pub open(pub) fn as_extern(self) -> Option<ExternId> {
        match self {
            Callee::Extern(eid) => Option::Some(eid),
            Callee::Direct(_) => Option::None,
        }
    }
}

/// Executable mirror of `pcb::blk::syntax::Inst<D>`.
///
/// Each variant stores its operand vector as `Vec<Opnd<D>>` (supporting `args.as_slice()` directly
/// in destructuring patterns), plus uniform `Inst::args` / `Inst::args_slice`
/// accessors.
#[derive(Clone, Eq, Quote)]
#[quote_of(pcb::blk::syntax::Inst)]
pub enum Inst<D: Dialect> {
    /// Single dialect operation `D::OpX` applied to block-local operands.
    Op(D::OpX, Vec<Opnd<D>>),
    /// Direct internal or extern call whose outputs bind sequentially in block order.
    Call(Callee, Vec<Opnd<D>>),
    /// Indirect call through a first-class function value (`fn` value or `#[dict]` vtable slot).
    CallInd(Opnd<D>, Vec<Opnd<D>>),
}

impl<D: Dialect> Drop for Inst<D> {
    effect E = Alloc + D::ValX::Drop;

    fn drop(self) with Alloc + D::ValX::Drop {
        match self {
            Inst::Op(_, args) => {
                let _ = args;
            }
            Inst::Call(_, args) => {
                let _ = args;
            }
            Inst::CallInd(target, args) => {
                let _ = (target, args);
            }
        }
    }
}

impl<D: Dialect> Inst<D> {
    /// Borrows the operand argument slice `&[Opnd<D>]` of any `Inst<D>` variant.
    pub fn args_slice(&self) -> (s: &[Opnd<D>])
        ensures match self {
            Inst::Op(_, args) => s.view() == args.view(),
            Inst::Call(_, args) => s.view() == args.view(),
            Inst::CallInd(_, args) => s.view() == args.view(),
        }
    {
        match self {
            Inst::Op(_, args) => args.as_slice(),
            Inst::Call(_, args) => args.as_slice(),
            Inst::CallInd(_, args) => args.as_slice(),
        }
    }

    /// Borrows the underlying argument vector `&Vec<Opnd<D>>` of any `Inst<D>` variant.
    pub fn args_vec(&self) -> (v: &Vec<Opnd<D>>)
        ensures v.as_slice().view() == self.args_slice().view()
    {
        match self {
            Inst::Op(_, args) => args,
            Inst::Call(_, args) => args,
            Inst::CallInd(_, args) => args,
        }
    }

    /// Extracts the dialect operation `D::OpX` when `self` is `Inst::Op(op, _)`.
    pub open(pub) fn as_op(&self) -> Option<D::OpX> {
        match self {
            Inst::Op(op, _) => Option::Some(Copy::copy(op)),
            _ => Option::None,
        }
    }

    /// Whether `self` is a direct or indirect call instruction (`Call` or `CallInd`).
    pub open(pub) fn is_call(&self) -> bool {
        match self {
            Inst::Call(_, _) | Inst::CallInd(_, _) => true,
            Inst::Op(_, _) => false,
        }
    }
}

/// Executable mirror of `pcb::blk::syntax::Edge<D>`.
#[derive(Clone, Eq, Quote)]
#[quote_of(pcb::blk::syntax::Edge)]
pub struct Edge<D: Dialect> {
    /// Destination block ID in `FunArena.blocks`.
    pub to: u32,
    /// Arguments passed positionally to destination block `to`'s parameters.
    pub args: Vec<Opnd<D>>,
}

impl<D: Dialect> Drop for Edge<D> {
    effect E = Alloc + D::ValX::Drop;

    fn drop(self) with Alloc + D::ValX::Drop {
        let Edge { to: _, args } = self;
        let _ = args;
    }
}

impl<D: Dialect> Edge<D> {
    /// Constructs an outgoing control-flow edge to block `to` carrying `args`.
    pub fn new(to: u32, args: Vec<Opnd<D>>) -> (e: Edge<D>)
        ensures e.to == to && e.args.view() == args.view()
    {
        Edge { to, args }
    }

    /// Borrows the edge argument operands as a slice.
    pub fn args_slice(&self) -> (s: &[Opnd<D>])
        ensures s.view() == self.args.view()
    {
        self.args.as_slice()
    }
}

/// Executable mirror of `pcb::blk::syntax::Term<D>`.
#[derive(Clone, Eq, Quote)]
#[quote_of(pcb::blk::syntax::Term)]
pub enum Term<D: Dialect> {
    /// Unconditional transfer along `Edge<D>`.
    Jump(Edge<D>),
    /// Two-way conditional transfer on `D::test(cond)` (`true` -> first edge, `false` -> second edge).
    Branch(Opnd<D>, Edge<D>, Edge<D>),
    /// Multi-way dispatch on `D::key(scrut)` via sorted `Tree<u64, Edge<D>>` with a fallback edge.
    Switch(Opnd<D>, Tree<u64, Edge<D>>, Edge<D>),
    /// Tail call transferring control directly to `Callee`.
    TailCall(Callee, Vec<Opnd<D>>),
    /// Normal function return yielding evaluated return operands.
    Return(Vec<Opnd<D>>),
    /// Explicit `trap(kind)` or kept `unreachable()` site carrying its `TrapCode`.
    Trap(TrapCode),
}

impl<D: Dialect> Drop for Term<D> {
    effect E = Alloc + D::ValX::Drop;

    fn drop(self) with Alloc + D::ValX::Drop {
        match self {
            Term::Jump(e) => {
                let _ = e;
            }
            Term::Branch(c, t, f) => {
                let _ = (c, t, f);
            }
            Term::Switch(s, cases, def) => {
                let _ = (s, cases, def);
            }
            Term::TailCall(_, args) => {
                let _ = args;
            }
            Term::Return(vals) => {
                let _ = vals;
            }
            Term::Trap(_) => {}
        }
    }
}

/// Executable mirror of `pcb::blk::syntax::Block<D>`.
#[derive(Clone, Eq, Quote)]
#[quote_of(pcb::blk::syntax::Block)]
pub struct Block<D: Dialect> {
    /// Parameter slot types bound on entry to this block.
    pub params: Vec<D::TyX>,
    /// Straight-line instructions paired with their sequential output slot types.
    pub body: Vec<(Inst<D>, Vec<D::TyX>)>,
    /// Block terminator transferring control, returning, or trapping.
    pub term: Term<D>,
}

impl<D: Dialect> Drop for Block<D> {
    effect E = Alloc + D::ValX::Drop;

    fn drop(self) with Alloc + D::ValX::Drop {
        let Block { params, body, term } = self;
        let _ = (params, body, term);
    }
}

impl<D: Dialect> Block<D> {
    /// Constructs a closed basic block from its parameter types, instruction body, and terminator.
    pub fn new(
        params: Vec<D::TyX>,
        body: Vec<(Inst<D>, Vec<D::TyX>)>,
        term: Term<D>,
    ) -> (b: Block<D>)
        ensures b.params.len() == params.len() && b.body.len() == body.len()
    {
        Block { params, body, term }
    }

    /// Number of straight-line instructions in `self.body`.
    pub fn inst_count(&self) -> (n: usize)
        ensures n == self.body.len()
    {
        self.body.len()
    }

    /// Borrows instruction `at` when `at < self.body.len()`.
    pub fn inst(&self, at: u32) -> (r: Option<&Inst<D>>)
        ensures r.is_some() <==> ((at as usize) < self.body.len())
    {
        match self.body.get(at as usize) {
            Option::Some(pair) => Option::Some(&pair.0),
            Option::None => Option::None,
        }
    }

    /// Borrows the output slot types of instruction `at` when `at < self.body.len()`.
    pub fn inst_res_tys(&self, at: u32) -> (r: Option<&[D::TyX]>)
        ensures r.is_some() <==> ((at as usize) < self.body.len())
    {
        match self.body.get(at as usize) {
            Option::Some(pair) => Option::Some(pair.1.as_slice()),
            Option::None => Option::None,
        }
    }

    /// Appends `(inst, res_tys)` to `self.body` and returns its zero-based instruction index.
    pub fn push_inst(&mut self, inst: Inst<D>, res_tys: Vec<D::TyX>) -> (at: u32) with Alloc
        requires self.body.len() < (u32::MAX as usize)
        ensures (at as usize) == old(self).body.len()
        ensures self.body.len() == old(self).body.len() + 1usize
    {
        let at = u32::narrow(self.body.len());
        self.body.push((inst, res_tys));
        at
    }

    /// Total flattened instruction result slots defined across `self.body`.
    pub fn total_results(&self) -> (n: usize)
        ensures true
    {
        let body = self.body.as_slice();
        let mut total: usize = 0usize;
        for i in 0usize..body.len()
            invariant i <= body.len()
        {
            total = match total.checked_add(body[i].1.len()) {
                Option::Some(next) => next,
                Option::None => usize::MAX,
            };
        }
        total
    }
}

// ---- Core Specification Exec Mirrors (`pcb/spec.tl`) ------------------------------------------------

/// Executable mirror of `pcb::spec::CoreOpnd` (operand inside a specification `CoreExpr`).
#[derive(Clone, Eq, Quote)]
#[quote_of(pcb::spec::CoreOpnd)]
pub enum CoreOpnd {
    /// Entry/block parameter index `k`.
    Param(u32),
    /// Instruction output slot `k`.
    Res(u32),
    /// Inline `Val` literal.
    Lit(Val),
}

impl Drop for CoreOpnd {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            CoreOpnd::Lit(v) => {
                let _ = v;
            }
            _ => {}
        }
    }
}

/// Executable mirror of `pcb::spec::SpecOp` (exact `Int`, logical, word, and freshness operators).
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::spec::SpecOp)]
pub enum SpecOp {
    /// Exact mathematical integer addition.
    IntAdd,
    /// Exact mathematical integer subtraction.
    IntSub,
    /// Exact mathematical integer multiplication.
    IntMul,
    /// Truncating-toward-zero integer quotient (`/`).
    IntTDiv,
    /// Truncating-toward-zero integer remainder (`%`).
    IntTMod,
    /// Euclidean integer quotient (`div_euclid`).
    IntEDiv,
    /// Non-negative Euclidean integer remainder (`rem_euclid`).
    IntEMod,
    /// Exact unary integer negation (`-x`).
    IntNeg,
    /// Kernel equality (`==`).
    Eq,
    /// Kernel inequality (`!=`).
    Ne,
    /// Exact integer `<` comparison.
    Lt,
    /// Exact integer `<=` comparison.
    Le,
    /// Short-circuiting boolean/propositional conjunction (`&&`).
    And,
    /// Short-circuiting boolean/propositional disjunction (`||`).
    Or,
    /// Boolean/propositional negation (`!`).
    Not,
    /// Propositional implication (`==>`).
    Implies,
    /// Propositional bi-implication (`<==>`).
    Iff,
    /// Fixed-width word-typed operation (`<<`, `>>`, `&`, `|`, `^`, word `<`/`<=`).
    WordOp(CoreOp),
    /// Trace-level disjoint token freshness clause required on token-returning externs.
    FreshTok,
}

/// Executable mirror of `pcb::spec::CoreExpr`.
///
/// `Vec<CoreExpr>` argument lists quote directly to unnested `pcb::spec::CoreExprs` (`Nil`/`Cons`)
/// literals so `numNested == 0` holds in the kernel.
#[derive(Clone, Eq, Quote)]
#[quote_of(pcb::spec::CoreExpr)]
pub enum CoreExpr {
    /// Point operand (`Param`, `Res`, or `Lit`).
    Val(CoreOpnd),
    /// Built-in specification operator applied to arguments.
    Op(SpecOp, Vec<CoreExpr>),
    /// Pure ghost helper call `ExtRef(args)`.
    Call(ExtRef, Vec<CoreExpr>),
    /// Pre-state `old(p)` snapshot of `&mut` parameter `k`.
    Old(u32),
    /// Output binder `k` in `ensures`.
    Result(u32),
}

impl Drop for CoreExpr {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            CoreExpr::Val(o) => {
                let _ = o;
            }
            CoreExpr::Op(_, args) => {
                let _ = args;
            }
            CoreExpr::Call(_, args) => {
                let _ = args;
            }
            _ => {}
        }
    }
}

/// Executable mirror of `pcb::spec::Clause` (named or anonymous specification clause with span).
#[derive(Clone, Eq, Quote)]
#[quote_of(pcb::spec::Clause)]
pub struct Clause {
    /// Optional clause label (`requires sorted: ..`, `invariant bounds: ..`).
    pub name: Option<ClauseName>,
    /// Source span for diagnostics and `--leaves` reporting (never `#k` ordinals).
    pub span: SpecSpan,
    /// Specification formula.
    pub expr: CoreExpr,
}

impl Drop for Clause {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let Clause { name: _, span: _, expr } = self;
        let _ = expr;
    }
}

/// Executable mirror of `pcb::spec::Row` (effect row summary attached to a Core contract).
#[derive(Clone, Eq, Default, Quote)]
#[quote_of(pcb::spec::Row)]
pub struct Row {
    /// Whether `div` is in the function's effect row.
    pub has_div: bool,
    /// Whether `trap` is in the function's effect row.
    pub has_trap: bool,
    /// Capability / user effect keys in the function's effect row.
    pub caps: Vec<u64>,
}

impl Drop for Row {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let Row { has_div: _, has_trap: _, caps } = self;
        let _ = caps;
    }
}

impl Row {
    /// Pure empty effect row `()` (`!has_div && !has_trap && caps.is_empty()`).
    pub fn pure() -> (r: Row)
        ensures !r.has_div && !r.has_trap && r.caps.len() == 0usize
    {
        Row {
            has_div: false,
            has_trap: false,
            caps: Vec::new(),
        }
    }

    /// Whether `self` is completely pure (`!has_div && !has_trap && caps.is_empty()`).
    pub open(pub) fn is_pure(&self) -> bool {
        !self.has_div && !self.has_trap && self.caps.len() == 0usize
    }
}

/// Executable mirror of `pcb::spec::Contract`.
#[derive(Clone, Eq, Default, Quote)]
#[quote_of(pcb::spec::Contract)]
pub struct Contract {
    /// Entry `requires` preconditions.
    pub pre: Vec<Clause>,
    /// Normal-return `ensures` postconditions.
    pub post: Vec<Clause>,
    /// Abort-edge `exits` clauses checked on `ctl` handler exits.
    pub exits: Vec<Clause>,
    /// Trap-freedom `ok_if` sufficient preconditions on `with trap` functions.
    pub ok_if: Vec<Clause>,
    /// Complete effect row summary.
    pub rows: Row,
}

impl Drop for Contract {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let Contract { pre, post, exits, ok_if, rows } = self;
        let _ = (pre, post, exits, ok_if, rows);
    }
}

impl Contract {
    /// Constructs an empty pure contract with zero clauses and `Row::pure()`.
    pub fn empty() -> (c: Contract)
        ensures c.pre.len() == 0usize
            && c.post.len() == 0usize
            && c.exits.len() == 0usize
            && c.ok_if.len() == 0usize
            && c.rows.is_pure()
    {
        Contract {
            pre: Vec::new(),
            post: Vec::new(),
            exits: Vec::new(),
            ok_if: Vec::new(),
            rows: Row::pure(),
        }
    }
}

/// Executable mirror of `pcb::spec::HeadSpec` (loop-head `cut` specification).
#[derive(Clone, Eq, Default, Quote)]
#[quote_of(pcb::spec::HeadSpec)]
pub struct HeadSpec {
    /// Written `invariant` clauses checked on loop entry and back edges.
    pub inv: Vec<Clause>,
    /// Framed outer clauses passed unchanged across every back edge (`frame`).
    pub framed: Vec<Clause>,
    /// Optional termination measure expression (`decreases`).
    pub decreases: Option<CoreExpr>,
}

impl Drop for HeadSpec {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let HeadSpec { inv, framed, decreases } = self;
        let _ = (inv, framed, decreases);
    }
}

/// Executable mirror of `pcb::spec::FunSpec` (Core-only per-function metadata).
#[derive(Clone, Eq, Default, Quote)]
#[quote_of(pcb::spec::FunSpec)]
pub struct FunSpec {
    /// Function contract (`pre`, `post`, `exits`, `ok_if`, `rows`).
    pub contract: Contract,
    /// Loop-head specifications indexed by block ID (`cut` blocks).
    pub heads: Tree<u32, HeadSpec>,
    /// Dense, components-first topological slot-type table (`TyIx -> TyShape`).
    pub types: Radix<TyShape>,
    /// Packed bitset marking which `TyIx` entries contain linear tokens.
    pub linear: BitSet,
    /// Extension operation references used inside this function (`OpKey -> ExtRef`).
    pub exts: Tree<OpKey, ExtRef>,
}

impl Drop for FunSpec {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let FunSpec { contract, heads, types, linear, exts } = self;
        let _ = (contract, heads, types, linear, exts);
    }
}

impl FunSpec {
    /// Constructs an empty pure `FunSpec` with zero heads, types, or extensions.
    pub fn empty() -> (s: FunSpec)
        ensures s.heads.len() == 0usize && s.types.len() == 0usize && s.exts.len() == 0usize
    {
        FunSpec {
            contract: Contract::empty(),
            heads: Tree::new(),
            types: Radix::new(),
            linear: BitSet::empty(),
            exts: Tree::new(),
        }
    }

    /// Whether block `blk` is a loop-head `cut` block in `self.heads`.
    pub fn is_cut_head(&self, blk: u32) -> (is_cut: bool)
        requires tree_entries_sorted(self.heads.view())
        ensures is_cut <==> self.heads.contains_key(&blk)
    {
        self.heads.contains_key(&blk)
    }
}

/// Executable mirror of `pcb::spec::NoTrap` (site-safety certificate fact).
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::spec::NoTrap)]
pub struct NoTrap {
    /// Function whose numbered site is certified trap-free.
    pub fun: FunId,
    /// Numbered site ID in `FunArena.sites`.
    pub site: u32,
}

impl NoTrap {
    /// Constructs a `NoTrap` reference for `(fun, site)`.
    pub open(pub) fn new(fun: FunId, site: u32) -> (nt: NoTrap)
        ensures nt.fun == fun && nt.site == site
    {
        NoTrap { fun, site }
    }
}

// ---- `FunArena<D>` (`pcb::blk::syntax::Fun<D>` Exec Mirror) -----------------------------------------

/// Ghost predicate asserting that `pt` addresses an existing straight-line instruction in `f`.
pub open(pub) ghost fn fun_has_inst<D: Dialect>(f: &FunArena<D>, pt: Pt) -> Prop {
    exists blk: Block<D> {
        crate::dialect::tree_lookup_spec(f.blocks.view(), pt.blk) == Option::Some(blk)
            && (pt.at as Nat) < blk.body.view().len()
    }
}

/// Executable single-function arena mirroring `pcb::blk::syntax::Fun<D>`.
///
/// Field layout matches `pcb::blk::syntax::Fun<D>` 1-to-1 (`arity`, `blocks`, `entry`, `sites`,
/// `spec`) so `#[derive(Quote)]` + `#[quote_of(pcb::blk::syntax::Fun)]` emits a direct literal.
#[derive(Clone, Eq, Quote)]
#[quote_of(pcb::blk::syntax::Fun)]
pub struct FunArena<D: Dialect> {
    /// Entry argument count (must equal the entry block's `params.len()`).
    pub arity: u32,
    /// Sorted map of block IDs to closed `Block<D>` nodes (quoted to balanced `pcb::tree::Tree`).
    pub blocks: Tree<u32, Block<D>>,
    /// Entry block ID in `blocks`.
    pub entry: u32,
    /// Numbered checked-op, call, and explicit-trap sites mapped to their program points.
    pub sites: Tree<u32, Pt>,
    /// Dialect-specific specification metadata (`FunSpec` in Core; `()` in machine dialects).
    pub spec: D::SpecX,
}

impl<D: Dialect> Drop for FunArena<D> {
    effect E = Alloc + D::ValX::Drop + D::SpecX::Drop;

    fn drop(self) with Alloc + D::ValX::Drop + D::SpecX::Drop {
        let FunArena { arity: _, blocks, entry: _, sites, spec } = self;
        let _ = (blocks, sites, spec);
    }
}

impl<D: Dialect> FunArena<D> {
    /// Constructs an empty `FunArena<D>` with entry arity `arity`, entry block `entry`, and `spec`.
    pub fn new(arity: u32, entry: u32, spec: D::SpecX) -> (f: FunArena<D>)
        ensures f.arity == arity
            && f.entry == entry
            && f.blocks.len() == 0usize
            && f.sites.len() == 0usize
    {
        FunArena {
            arity,
            blocks: Tree::new(),
            entry,
            sites: Tree::new(),
            spec,
        }
    }

    /// Number of basic blocks stored in `self.blocks`.
    pub fn block_count(&self) -> (n: usize)
        ensures n == self.blocks.len()
    {
        self.blocks.len()
    }

    /// Number of numbered trap/call sites stored in `self.sites`.
    pub fn site_count(&self) -> (n: usize)
        ensures n == self.sites.len()
    {
        self.sites.len()
    }

    /// Looks up block `blk_id` in `self.blocks`.
    pub fn block(&self, blk_id: u32) -> (r: Option<&Block<D>>)
        requires tree_entries_sorted(self.blocks.view())
        ensures r.is_some() <==> self.blocks.contains_key(&blk_id)
    {
        self.blocks.get(&blk_id)
    }

    /// Looks up the entry block `self.entry` in `self.blocks`.
    pub fn entry_block(&self) -> (r: Option<&Block<D>>)
        requires tree_entries_sorted(self.blocks.view())
        ensures r.is_some() <==> self.blocks.contains_key(&self.entry)
    {
        self.blocks.get(&self.entry)
    }

    /// Inserts or replaces block `blk_id` in `self.blocks`.
    pub fn insert_block(&mut self, blk_id: u32, blk: Block<D>) -> (prev: Option<Block<D>>)
        with Alloc
        requires tree_entries_sorted(self.blocks.view())
        ensures tree_entries_sorted(self.blocks.view())
        ensures self.blocks.contains_key(&blk_id)
    {
        self.blocks.insert(blk_id, blk)
    }

    /// Returns every straight-line instruction program point `Pt { blk, at }` across `self.blocks`
    /// in deterministic ascending `(blk, at)` walk order (`for pt in f.points()`).
    pub fn points(&self) -> (pts: Vec<Pt>) with Alloc
        requires tree_entries_sorted(self.blocks.view())
        ensures forall i: Nat {
            i < pts.view().len() ==> fun_has_inst(self, pts.view().index_at(i))
        }
    {
        let blocks = self.blocks.as_slice();
        let mut pts: Vec<Pt> = Vec::new();
        for bi in 0usize..blocks.len()
            invariant forall k: Nat {
                k < pts.view().len() ==> fun_has_inst(self, pts.view().index_at(k))
            }
        {
            let blk_id = blocks[bi].0;
            let body_len = blocks[bi].1.body.len();
            let limit = if body_len <= (u32::MAX as usize) {
                body_len
            } else {
                u32::MAX as usize
            };
            for at_idx in 0usize..limit
                invariant forall k: Nat {
                    k < pts.view().len() ==> fun_has_inst(self, pts.view().index_at(k))
                }
            {
                pts.push(Pt::new(blk_id, u32::narrow(at_idx)));
            }
        }
        pts
    }

    /// Checked instruction lookup returning `Option::Some(&Inst<D>)` when `pt` is valid in `self`.
    pub fn try_inst(&self, pt: Pt) -> (r: Option<&Inst<D>>)
        requires tree_entries_sorted(self.blocks.view())
        ensures r.is_some() <==> fun_has_inst(self, pt)
    {
        match self.blocks.get(&pt.blk) {
            Option::Some(blk) => blk.inst(pt.at),
            Option::None => Option::None,
        }
    }

    /// Direct instruction lookup at a valid program point `pt` (`f.inst(pt)`).
    pub fn inst(&self, pt: Pt) -> (ins: &Inst<D>)
        requires tree_entries_sorted(self.blocks.view()) && fun_has_inst(self, pt)
        ensures self.try_inst(pt) == Option::Some(ins)
    {
        match self.try_inst(pt) {
            Option::Some(ins) => ins,
            Option::None => unreachable(),
        }
    }

    /// Replaces the instruction at valid program point `pt` in place, preserving its output slot
    /// types (`out.set(pt, Inst::Op(..))`).
    pub fn set(&mut self, pt: Pt, inst: Inst<D>) with Alloc + D::ValX::Drop
        requires tree_entries_sorted(self.blocks.view()) && fun_has_inst(self, pt)
        ensures tree_entries_sorted(self.blocks.view())
        ensures fun_has_inst(self, pt)
        ensures *self.inst(pt) == inst
    {
        let mut lo: usize = 0usize;
        let mut hi: usize = self.blocks.entries.len();
        while lo < hi
            invariant lo <= hi && hi <= self.blocks.entries.len()
            invariant forall i in 0usize..lo { self.blocks.entries[i].0 < pt.blk }
            invariant forall j in hi..self.blocks.entries.len() { pt.blk < self.blocks.entries[j].0 }
            decreases hi - lo
        {
            let mid = lo + (hi - lo) / 2usize;
            match self.blocks.entries[mid].0.cmp(&pt.blk) {
                Ordering::Less => lo = mid + 1usize,
                Ordering::Greater => hi = mid,
                Ordering::Equal => {
                    let at_idx = pt.at as usize;
                    self.blocks.entries.update(mid, |entry: &mut (u32, Block<D>)| {
                        entry.1.body.update(at_idx, |pair| {
                            let old_inst = replace(&mut pair.0, inst);
                            let _ = old_inst;
                        });
                    });
                    return;
                }
            }
        }
        let _ = inst;
        unreachable()
    }

    /// Registers numbered trap/call site `site_id -> pt` in `self.sites`.
    pub fn add_site(&mut self, site_id: u32, pt: Pt) -> (prev: Option<Pt>) with Alloc
        requires tree_entries_sorted(self.sites.view())
        ensures tree_entries_sorted(self.sites.view())
        ensures self.sites.contains_key(&site_id)
    {
        self.sites.insert(site_id, pt)
    }

    /// Looks up the program point registered at numbered site `site_id`.
    pub fn pt_of_site(&self, site_id: u32) -> (pt: Option<Pt>)
        requires tree_entries_sorted(self.sites.view())
        ensures pt.is_some() <==> self.sites.contains_key(&site_id)
    {
        match self.sites.get(&site_id) {
            Option::Some(p) => Option::Some(p.copy()),
            Option::None => Option::None,
        }
    }

    /// Reverse-looks up the numbered site ID mapped to `pt` (if `pt` is a trapping or call site).
    pub fn site_of(&self, pt: Pt) -> (site: Option<u32>)
        requires tree_entries_sorted(self.sites.view())
        ensures match site {
            Option::Some(id) => self.pt_of_site(id) == Option::Some(pt),
            Option::None => true,
        }
    {
        let sites = self.sites.as_slice();
        for i in 0usize..sites.len()
            invariant i <= sites.len()
        {
            if sites[i].1 == pt {
                return Option::Some(sites[i].0);
            }
        }
        Option::None
    }
}

// ---- Laws -------------------------------------------------------------------------------------------

/// `Row::pure()` satisfies `is_pure()`.
#[simp]
pub law row_pure_is_pure()
    ensures Row::pure().is_pure()
    by crush([Row::pure::ensures(), Row::is_pure]);

/// `Contract::empty()` carries zero clauses and a pure row.
#[simp]
pub law contract_empty_is_pure()
    ensures Contract::empty().rows.is_pure()
    by crush([Contract::empty::ensures()]);

/// `FunArena::new` initializes zero blocks and zero sites.
#[simp]
pub law fun_arena_new_empty<D: Dialect>(arity: u32, entry: u32, spec: D::SpecX)
    ensures FunArena::<D>::new(arity, entry, spec).block_count() == 0usize
        && FunArena::<D>::new(arity, entry, spec).site_count() == 0usize
    by crush([
        FunArena::<D>::new::ensures(arity, entry, spec),
        FunArena::<D>::block_count::ensures(&FunArena::<D>::new(arity, entry, spec)),
        FunArena::<D>::site_count::ensures(&FunArena::<D>::new(arity, entry, spec)),
    ]);
