//! Closed-block IR syntax for all `pcb` dialects (`pcb/blk/syntax.tl`).
//!
//! Ghost-only AST definitions bound 1-to-1 to `pcb/lean/Blk.lean` (`Pcb.ExternId`, `Pcb.Pt`,
//! `Pcb.Opnd`, `Pcb.Callee`, `Pcb.Inst`, `Pcb.Edge`, `Pcb.Term`, `Pcb.Block`, `Pcb.Fun`,
//! `Pcb.ExternSig`, `Pcb.Prog`). Every basic block is closed — reading only its own parameters
//! and sequentially numbered instruction outputs — and maps use literal `Tree`s.

use crate::corelang::ext::ExtRef;
use crate::dialect::{Dialect, FunId, TrapCode};
use crate::spec::Contract;
use crate::tree::{KeyOrd, Tree};
use lang::ghost_num::Nat;
use lang::option::Option;
use lang::seq::Seq;

/// Stable 64-bit symbol digest of an imported foreign or syscall extern (`Pcb.ExternId`).
#[kernel("Pcb.ExternId")]
pub ghost struct ExternId(pub u64);

impl ExternId {
    /// Extracts the raw 64-bit extern symbol digest.
    pub open(pub) fn raw(self) -> (w: u64)
        ensures w == self.0
    {
        self.0
    }

    /// Strict ordering on `ExternId` digests for `Tree<ExternId, ..>` lookups (`Pcb.ExternId.lt`).
    #[kernel("Pcb.ExternId.lt")]
    pub fn lt(self, other: ExternId) -> bool;

    /// Boolean equality on `ExternId` digests (`Pcb.ExternId.beq`).
    #[kernel("Pcb.ExternId.beq")]
    pub fn beq(self, other: ExternId) -> (eq: bool)
        ensures eq <==> (self == other);

    /// `a.beq(b) == true` implies `a == b` (`Pcb.ExternId.eq_of_beq`).
    #[kernel("Pcb.ExternId.eq_of_beq")]
    pub law eq_of_beq(a: ExternId, b: ExternId)
        requires a.beq(b) == true
        ensures a == b;
}

impl KeyOrd for ExternId {
    #[kernel("Pcb.ExternId.lt")]
    fn lt(a: ExternId, b: ExternId) -> bool;

    #[kernel("Pcb.ExternId.beq")]
    fn eq(a: ExternId, b: ExternId) -> bool;
}

/// Intra-function program point `(blk, at)` (`Pcb.Pt`).
/// `at < blk.body.len()` addresses straight-line instruction `at`, while `at == blk.body.len()`
/// addresses the block's terminator.
#[kernel("Pcb.Pt")]
pub ghost struct Pt {
    /// Block identifier in `Fun.blocks`.
    pub blk: Nat,
    /// Zero-based instruction index within `blk.body` (or `blk.body.len()` for `blk.term`).
    pub at: Nat,
}

impl Pt {
    /// Structural boolean equality on program points (`Pcb.Pt.beq`).
    #[kernel("Pcb.Pt.beq")]
    pub fn beq(self, other: Pt) -> (eq: bool)
        ensures eq <==> (self == other);

    /// `a.beq(b) == true` implies `a == b` (`Pcb.Pt.eq_of_beq`).
    #[kernel("Pcb.Pt.eq_of_beq")]
    pub law eq_of_beq(a: Pt, b: Pt)
        requires a.beq(b) == true
        ensures a == b;
}

/// Closed-block local operand (`Pcb.Opnd`).
#[kernel("Pcb.Opnd")]
pub ghost enum Opnd<D: Dialect> {
    /// Block parameter index `k` (`0 <= k < block.params.len()`).
    Param(Nat),
    /// Earlier instruction output slot `k` within the current block's flattened outputs.
    Res(Nat),
    /// Inline dialect value literal (`wf` forbids literal tokens in Core).
    Lit(D::Val),
}

/// Direct internal function or imported extern call target (`Pcb.Callee`).
#[kernel("Pcb.Callee")]
pub ghost enum Callee {
    /// Direct call to an internal function in `Prog.funs`.
    Direct(FunId),
    /// Call to an imported foreign or syscall entry in `Prog.externs`.
    Extern(ExternId),
}

/// Straight-line instruction inside a closed basic block (`Pcb.Inst`).
#[kernel("Pcb.Inst")]
pub ghost enum Inst<D: Dialect> {
    /// Single dialect operation `D::Op` applied to block-local operands.
    Op(D::Op, Seq<Opnd<D>>),
    /// Direct internal or extern call whose outputs bind sequentially in block order.
    Call(Callee, Seq<Opnd<D>>),
    /// Indirect call through a first-class function value (`fn` value or `#[dict]` vtable slot).
    CallInd(Opnd<D>, Seq<Opnd<D>>),
}

/// Outgoing control-flow edge passing evaluated operands to target block `to`'s parameters (`Pcb.Edge`).
#[kernel("Pcb.Edge")]
pub ghost struct Edge<D: Dialect> {
    /// Destination block ID in `Fun.blocks`.
    pub to: Nat,
    /// Arguments passed positionally to `Fun.blocks.get_nat(to)`'s parameters.
    pub args: Seq<Opnd<D>>,
}

/// Closed basic-block terminator where all control flow splits (`Pcb.Term`).
#[kernel("Pcb.Term")]
pub ghost enum Term<D: Dialect> {
    /// Unconditional transfer along `Edge<D>`.
    Jump(Edge<D>),
    /// Two-way conditional transfer on `D::test(cond)` (`true` -> first edge, `false` -> second edge).
    Branch(Opnd<D>, Edge<D>, Edge<D>),
    /// Multi-way dispatch on `D::key(scrut)` via literal `Tree<Nat, Edge<D>>` with a fallback default edge.
    Switch(Opnd<D>, Tree<Nat, Edge<D>>, Edge<D>),
    /// Tail call transferring control directly to `Callee`.
    TailCall(Callee, Seq<Opnd<D>>),
    /// Normal function return yielding evaluated return operands.
    Return(Seq<Opnd<D>>),
    /// Explicit `trap(kind)` or kept `unreachable()` site carrying its `TrapCode`.
    Trap(TrapCode),
}

/// Closed basic block in dialect `D` (`Pcb.Block`).
#[kernel("Pcb.Block")]
pub ghost struct Block<D: Dialect> {
    /// Parameter slot types bound on entry to this block.
    pub params: Seq<D::Ty>,
    /// Straight-line instructions paired with their output slot types.
    pub body: Seq<(Inst<D>, Seq<D::Ty>)>,
    /// Block terminator transferring control, returning, or trapping.
    pub term: Term<D>,
}

/// Function in dialect `D` (`Pcb.Fun`).
#[kernel("Pcb.Fun")]
pub ghost struct Fun<D: Dialect> {
    /// Entry argument count (must equal the entry block's `params.len()`).
    pub arity: Nat,
    /// Literal balanced `Tree` mapping block IDs to closed `Block<D>` nodes.
    pub blocks: Tree<Nat, Block<D>>,
    /// Entry block ID in `blocks`.
    pub entry: Nat,
    /// Numbered checked-op, call, and explicit-trap sites mapped to their program points.
    pub sites: Tree<Nat, Pt>,
    /// Dialect-specific specification metadata (`FunSpec` in Core; `()` in machine dialects).
    pub spec: D::Spec,
}

impl<D: Dialect> Fun<D> {
    /// Looks up block `b` by value in `self.blocks`.
    pub open(pub) fn get_block(&self, b: Nat) -> (blk: Option<Block<D>>)
        ensures blk == self.blocks.get_nat(b)
    {
        self.blocks.get_nat(b)
    }

    /// Looks up site `site_id` by value in `self.sites`.
    pub open(pub) fn get_site(&self, site_id: Nat) -> (pt: Option<Pt>)
        ensures pt == self.sites.get_nat(site_id)
    {
        self.sites.get_nat(site_id)
    }
}

/// Imported foreign or syscall signature carrying arity, token-return flag, contract, and answer ref (`Pcb.ExternSig`).
#[kernel("Pcb.ExternSig")]
pub ghost struct ExternSig {
    /// Expected argument count of the extern call.
    pub arity: Nat,
    /// Whether the extern mints linear permission tokens (requiring a `SpecOp::FreshTok` postcondition clause).
    pub returns_token: bool,
    /// Assumed/verified contract of the extern operation.
    pub contract: Contract,
    /// Reference to the ghost answer function `g_e(trace, args)` witnessing `ext_satisfiable`.
    pub answer: ExtRef,
}

/// Proof-carrying block program in dialect `D` (`Pcb.Prog`).
#[kernel("Pcb.Prog")]
pub ghost struct Prog<D: Dialect> {
    /// Literal balanced `Tree` mapping `FunId`s to dialect functions.
    pub funs: Tree<FunId, Fun<D>>,
    /// Literal balanced `Tree` mapping `ExternId`s to imported extern signatures.
    pub externs: Tree<ExternId, ExternSig>,
}

impl<D: Dialect> Prog<D> {
    /// Looks up function `f` by value in `self.funs` (`Option<Fun<D>>`).
    pub open(pub) fn get_fun(&self, f: FunId) -> (fd: Option<Fun<D>>)
        ensures fd == self.funs.get(f)
    {
        self.funs.get(f)
    }

    /// Whether function `f` is present in `self.funs`.
    pub open(pub) fn has_fun(&self, f: FunId) -> (present: bool)
        ensures present <==> self.funs.get(f).is_some()
    {
        self.funs.get(f).is_some()
    }

    /// Extracts function `f` under precondition `self.funs.get(f).is_some()` (`p.fun(f)`).
    pub open(pub) fn fun(&self, f: FunId) -> (fd: Fun<D>)
        requires self.funs.get(f).is_some()
        ensures self.funs.get(f) == Option::Some(fd)
    {
        self.funs.get(f).unwrap()
    }

    /// Looks up extern signature `eid` by value in `self.externs` (`Option<ExternSig>`).
    pub open(pub) fn get_extern(&self, eid: ExternId) -> (sig: Option<ExternSig>)
        ensures sig == self.externs.get(eid)
    {
        self.externs.get(eid)
    }
}
