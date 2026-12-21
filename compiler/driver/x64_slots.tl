//! Shared frame slots for arrays and aggregates (`compiler/driver/x64_slots.tl`).
//!
//! Arrays and aggregates are values, so each MIR value names its own. Two of them may still use one
//! slot when nothing can tell: `a[i] = x` then writes in place, and a jump moves nothing. Operands
//! are block-local (a value crosses a jump only as an edge argument into a block parameter), so
//! liveness is one walk of each block, plus whatever a live slice points into.
//!
//! A value conflicts with everything that is still needed when it is written: what is live after the
//! instruction, its operands, and everything any of those points into. The exception is the operand
//! the result starts as a copy of (`SetField`, `Update`, `Select`, `Take`): the result may take its
//! slot once that operand is dead. An edge writes all parameters of a block together, so they
//! conflict with each other and with what is live on entry. Scalars and slices keep private slots.

use crate::x64_asm::{Gen, Mem};
use crate::x64_types::{XShape, XTypes};
use crate::x64_values::FnCtx;
use ir::dialect::DefaultOracle;
use ir::fun::{Edge, FunArena, Inst, Opnd, Term};
use lang::bool::bool;
use lang::drop::Drop;
use lang::int::{i32, u32, u64, usize};
use lang::option::Option;
use machine::mir::dialect::{MirD, MirOpX};
use machine::x64::dialect::REG_RBP;
use pcb::corelang::ext::EmptyExts;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;

/// Whether values of type `t` may share frame slots.
pub fn x64_shared(tys: &XTypes, t: u32) -> bool with trap {
    match tys.shape(t) {
        XShape::Arr(_, _) | XShape::Agg => tys.words(t) > 0u64,
        _ => false,
    }
}

fn x64_is_arr(tys: &XTypes, t: u32) -> bool with trap {
    match tys.shape(t) {
        XShape::Arr(_, _) => true,
        _ => false,
    }
}

/// A bit matrix, `w` words to a row.
struct Bits {
    w: usize,
    words: Vec<u64>,
}

impl Drop for Bits {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let Bits { w: _, words } = self;
        let _ = words;
    }
}

impl Bits {
    fn new(rows: usize, cols: usize) -> Bits with Alloc + trap {
        let w = (cols + 63usize) / 64usize;
        let mut words: Vec<u64> = Vec::with_capacity(rows * w);
        for _ in 0usize..rows * w {
            words.push(0u64);
        }
        Bits { w, words }
    }

    fn get(&self, r: usize, c: usize) -> bool with trap {
        ((self.words[r * self.w + c / 64usize] >> u32::truncate(c % 64usize)) & 1u64) != 0u64
    }

    /// Sets a bit; whether it was clear.
    fn set(&mut self, r: usize, c: usize) -> bool with trap {
        let at = r * self.w + c / 64usize;
        let old = self.words[at];
        let new = old | (1u64 << u32::truncate(c % 64usize));
        self.words[at] = new;
        new != old
    }

    fn clear(&mut self, r: usize, c: usize) with trap {
        let at = r * self.w + c / 64usize;
        let old = self.words[at];
        self.words[at] = old & !(1u64 << u32::truncate(c % 64usize));
    }

    /// Adds row `s` to row `r`; whether that changed row `r`.
    fn join(&mut self, r: usize, s: usize) -> bool with trap {
        let mut changed = false;
        for k in 0usize..self.w {
            let old = self.words[r * self.w + k];
            let new = old | self.words[s * self.w + k];
            if new != old {
                self.words[r * self.w + k] = new;
                changed = true;
            }
        }
        changed
    }

    /// Adds row `s` of `from`, which has the same width, to row `r`.
    fn add(&mut self, r: usize, from: &Bits, s: usize) with trap {
        for k in 0usize..self.w {
            let old = self.words[r * self.w + k];
            self.words[r * self.w + k] = old | from.words[s * from.w + k];
        }
    }

    fn meets(&self, r: usize, other: &Bits, s: usize) -> bool with trap {
        for k in 0usize..self.w {
            if (self.words[r * self.w + k] & other.words[s * other.w + k]) != 0u64 {
                return true;
            }
        }
        false
    }
}

/// One instruction: its results are the values `res0..res0 + nres`.
struct XInst {
    res0: usize,
    nres: usize,
    /// The value of each operand; `None` for a literal.
    args: Vec<Option<usize>>,
    /// `(operand position, result)`: the result starts as a copy of that operand.
    copies: Vec<(usize, usize)>,
    call: bool,
}

impl Drop for XInst {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let XInst { res0: _, nres: _, args, copies, call: _ } = self;
        let _ = (args, copies);
    }
}

/// An edge to dense block `to`.
struct XJump {
    to: usize,
    args: Vec<Option<usize>>,
}

impl Drop for XJump {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let XJump { to: _, args } = self;
        let _ = args;
    }
}

struct XBlock {
    insts: Vec<XInst>,
    jumps: Vec<XJump>,
    /// Values the terminator reads itself.
    uses: Vec<Option<usize>>,
}

impl Drop for XBlock {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let XBlock { insts, jumps, uses } = self;
        let _ = (insts, jumps, uses);
    }
}

fn x64_operands(cx: &FnCtx, b: usize, ops: &Vec<Opnd<MirD<DefaultOracle, EmptyExts>>>)
    -> Vec<Option<usize>> with Alloc + trap
{
    let mut out: Vec<Option<usize>> = Vec::with_capacity(ops.len());
    for i in 0usize..ops.len() {
        out.push(cx.slot_in(b, &ops[i]));
    }
    out
}

fn x64_jump(cx: &FnCtx, blk_ids: &[u32], b: usize, e: &Edge<MirD<DefaultOracle, EmptyExts>>, out: &mut Vec<XJump>)
    with Alloc + trap
{
    // An edge to a missing block is refused when the jump is compiled.
    for t in 0usize..blk_ids.len() {
        if blk_ids[t] == e.to {
            out.push(XJump { to: t, args: x64_operands(cx, b, &e.args) });
            return;
        }
    }
}

fn x64_block(
    cx: &FnCtx,
    mir_fun: &FunArena<MirD<DefaultOracle, EmptyExts>>,
    blk_ids: &[u32],
    b: usize,
) -> XBlock with Alloc + trap {
    let mb = &mir_fun.blocks.entries[b].1;
    let mut insts: Vec<XInst> = Vec::with_capacity(mb.body.len());
    let mut rs = cx.blk_base[b] + cx.blk_np[b];
    for ii in 0usize..mb.body.len() {
        let nres = mb.body[ii].1.len();
        let mut copies: Vec<(usize, usize)> = Vec::new();
        let mut call = false;
        let args = match &mb.body[ii].0 {
            Inst::Op(op, ops) => {
                match *op {
                    MirOpX::Update | MirOpX::UpdateU | MirOpX::SetField(_) => {
                        copies.push((0usize, rs));
                    }
                    MirOpX::Take(_) => {
                        if nres == 2usize {
                            copies.push((0usize, rs + 1usize));
                        }
                    }
                    MirOpX::Select => {
                        copies.push((1usize, rs));
                        copies.push((2usize, rs));
                    }
                    _ => {}
                }
                x64_operands(cx, b, ops)
            }
            Inst::Call(_, ops) => {
                call = true;
                x64_operands(cx, b, ops)
            }
            // Refused when compiled.
            Inst::CallInd(_, ops) => x64_operands(cx, b, ops),
        };
        insts.push(XInst { res0: rs, nres, args, copies, call });
        rs += nres;
    }
    let mut jumps: Vec<XJump> = Vec::new();
    let mut uses: Vec<Option<usize>> = Vec::new();
    match &mb.term {
        Term::Jump(e) => x64_jump(cx, blk_ids, b, e, &mut jumps),
        Term::Branch(cond, t, f) => {
            uses.push(cx.slot_in(b, cond));
            x64_jump(cx, blk_ids, b, t, &mut jumps);
            x64_jump(cx, blk_ids, b, f, &mut jumps);
        }
        Term::Switch(scrut, cases, def) => {
            uses.push(cx.slot_in(b, scrut));
            for i in 0usize..cases.entries.len() {
                x64_jump(cx, blk_ids, b, &cases.entries[i].1, &mut jumps);
            }
            x64_jump(cx, blk_ids, b, def, &mut jumps);
        }
        Term::Return(vals) => uses = x64_operands(cx, b, vals),
        Term::TailCall(_, ops) => uses = x64_operands(cx, b, ops),
        Term::Trap(_) => {}
    }
    XBlock { insts, jumps, uses }
}

/// Row `s`: the shared values that value `s` may point into. Only arrays are pointed into: a slice
/// is made from one by a sub-slice, or wherever an array is stored as a slice.
fn x64_points_to(tys: &XTypes, cx: &FnCtx, blocks: &Vec<XBlock>, dense: &Vec<usize>, m: usize)
    -> Bits with Alloc + div + trap
{
    let n = cx.slot_ty.len();
    let mut pts = Bits::new(n, m);
    let mut changed = true;
    while changed {
        changed = false;
        for b in 0usize..blocks.len() {
            let blk = &blocks[b];
            for ii in 0usize..blk.insts.len() {
                let inst = &blk.insts[ii];
                for r in inst.res0..inst.res0 + inst.nres {
                    let rt = cx.slot_ty[r];
                    for a in 0usize..inst.args.len() {
                        if let Option::Some(s) = inst.args[a] {
                            if pts.join(r, s) {
                                changed = true;
                            }
                            let st = cx.slot_ty[s];
                            if tys.has_ref(rt) && st != rt && x64_is_arr(tys, st) && dense[s] < m {
                                if pts.set(r, dense[s]) {
                                    changed = true;
                                }
                            }
                        }
                    }
                    // A returned reference may point into an array the same call writes back.
                    if inst.call && tys.has_ref(rt) {
                        for w in inst.res0..inst.res0 + inst.nres {
                            let wt = cx.slot_ty[w];
                            if wt != rt && x64_is_arr(tys, wt) && dense[w] < m {
                                if pts.set(r, dense[w]) {
                                    changed = true;
                                }
                            }
                        }
                    }
                }
            }
            for j in 0usize..blk.jumps.len() {
                let jump = &blk.jumps[j];
                for i in 0usize..jump.args.len() {
                    if i < cx.blk_np[jump.to] {
                        if let Option::Some(s) = jump.args[i] {
                            let p = cx.blk_base[jump.to] + i;
                            if pts.join(p, s) {
                                changed = true;
                            }
                            let st = cx.slot_ty[s];
                            let pt = cx.slot_ty[p];
                            if tys.has_ref(pt) && st != pt && x64_is_arr(tys, st) && dense[s] < m {
                                if pts.set(p, dense[s]) {
                                    changed = true;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    pts
}

/// The shared values that hold something still needed: the live ones, and what a live value points
/// into. `live` covers the block's values, which start at `base`.
fn x64_needed(live: &Vec<bool>, base: usize, pts: &Bits, dense: &Vec<usize>, m: usize) -> Bits
    with Alloc + trap
{
    let mut needed = Bits::new(1usize, m);
    for k in 0usize..live.len() {
        if live[k] {
            let v = base + k;
            if dense[v] < m {
                let _ = needed.set(0usize, dense[v]);
            }
            needed.add(0usize, pts, v);
        }
    }
    needed
}

fn x64_mark(live: &mut Vec<bool>, base: usize, vals: &Vec<Option<usize>>) with trap {
    for i in 0usize..vals.len() {
        if let Option::Some(s) = vals[i] {
            live[s - base] = true;
        }
    }
}

/// Which shared values must not have one slot, as a symmetric matrix.
fn x64_conflicts(cx: &FnCtx, blocks: &Vec<XBlock>, pts: &Bits, dense: &Vec<usize>, m: usize) -> Bits
    with Alloc + trap
{
    let mut conf = Bits::new(m, m);
    for b in 0usize..blocks.len() {
        let blk = &blocks[b];
        let base = cx.blk_base[b];
        let mut live: Vec<bool> = Vec::with_capacity(cx.blk_ns[b]);
        for _ in 0usize..cx.blk_ns[b] {
            live.push(false);
        }
        x64_mark(&mut live, base, &blk.uses);
        for j in 0usize..blk.jumps.len() {
            x64_mark(&mut live, base, &blk.jumps[j].args);
        }
        for back in 0usize..blk.insts.len() {
            let inst = &blk.insts[blk.insts.len() - 1usize - back];
            for r in inst.res0..inst.res0 + inst.nres {
                live[r - base] = false;
            }
            let needed = x64_needed(&live, base, pts, dense, m);
            for r in inst.res0..inst.res0 + inst.nres {
                let d = dense[r];
                if d >= m {
                    continue;
                }
                conf.add(d, &needed, 0usize);
                conf.add(d, pts, r);
                for w in inst.res0..inst.res0 + inst.nres {
                    if w != r && dense[w] < m {
                        let _ = conf.set(d, dense[w]);
                    }
                }
                for a in 0usize..inst.args.len() {
                    if let Option::Some(s) = inst.args[a] {
                        conf.add(d, pts, s);
                        let mut copied = false;
                        for c in 0usize..inst.copies.len() {
                            let (pos, res) = inst.copies[c];
                            if pos == a && res == r {
                                copied = true;
                            }
                        }
                        if !copied && dense[s] < m {
                            let _ = conf.set(d, dense[s]);
                        }
                    }
                }
            }
            x64_mark(&mut live, base, &inst.args);
        }
        let needed = x64_needed(&live, base, pts, dense, m);
        for i in 0usize..cx.blk_np[b] {
            let d = dense[base + i];
            if d >= m {
                continue;
            }
            conf.add(d, &needed, 0usize);
            for k in 0usize..cx.blk_np[b] {
                if dense[base + k] < m {
                    let _ = conf.set(d, dense[base + k]);
                }
            }
        }
    }
    for d in 0usize..m {
        conf.clear(d, d);
    }
    for d in 0usize..m {
        for e in 0usize..m {
            if conf.get(d, e) {
                let _ = conf.set(e, d);
            }
        }
    }
    conf
}

/// Classes of values that will have one slot: `conf` and `members` hold each class's rows at its
/// representative.
struct Classes {
    up: Vec<usize>,
    conf: Bits,
    members: Bits,
}

impl Drop for Classes {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let Classes { up, conf, members } = self;
        let _ = (up, conf, members);
    }
}

impl Classes {
    fn find(&self, d: usize) -> usize with div + trap {
        let mut at = d;
        while self.up[at] != at {
            at = self.up[at];
        }
        at
    }

    /// Puts two values of one type in one slot, unless some member of one conflicts with some
    /// member of the other.
    fn unite(&mut self, tys_match: bool, d: usize, e: usize) with div + trap {
        let a = self.find(d);
        let b = self.find(e);
        if a == b || !tys_match || self.conf.meets(a, &self.members, b) {
            return;
        }
        self.up[b] = a;
        let _ = self.conf.join(a, b);
        let _ = self.members.join(a, b);
    }
}

/// Gives the values `s` and `t` one slot when both may share and nothing forbids it.
fn x64_unite(cls: &mut Classes, cx: &FnCtx, dense: &Vec<usize>, m: usize, s: usize, t: usize)
    with div + trap
{
    if dense[s] < m && dense[t] < m {
        cls.unite(cx.slot_ty[s] == cx.slot_ty[t], dense[s], dense[t]);
    }
}

/// Allocates the frame slots of the values that may share them (`x64_shared`), which the caller left
/// unallocated. A function without such values is untouched.
pub fn x64_share_slots(
    g: &mut Gen,
    tys: &XTypes,
    cx: &mut FnCtx,
    mir_fun: &FunArena<MirD<DefaultOracle, EmptyExts>>,
    blk_ids: &[u32],
) with Alloc + div + trap {
    let n = cx.slot_ty.len();
    let mut vals: Vec<usize> = Vec::new();
    let mut dense: Vec<usize> = Vec::with_capacity(n);
    for s in 0usize..n {
        if x64_shared(tys, cx.slot_ty[s]) {
            dense.push(vals.len());
            vals.push(s);
        } else {
            dense.push(n);
        }
    }
    let m = vals.len();
    if m == 0usize {
        return;
    }
    let mut blocks: Vec<XBlock> = Vec::with_capacity(blk_ids.len());
    for b in 0usize..blk_ids.len() {
        blocks.push(x64_block(cx, mir_fun, blk_ids, b));
    }
    let pts = x64_points_to(tys, cx, &blocks, &dense, m);
    let conf = x64_conflicts(cx, &blocks, &pts, &dense, m);
    let mut up: Vec<usize> = Vec::with_capacity(m);
    let mut members = Bits::new(m, m);
    for d in 0usize..m {
        up.push(d);
        let _ = members.set(d, d);
    }
    let mut cls = Classes { up, conf, members };

    // First the copies an instruction makes, so that an update is in place; then the edges.
    for b in 0usize..blocks.len() {
        for ii in 0usize..blocks[b].insts.len() {
            let inst = &blocks[b].insts[ii];
            for c in 0usize..inst.copies.len() {
                let (pos, res) = inst.copies[c];
                if pos < inst.args.len() {
                    if let Option::Some(s) = inst.args[pos] {
                        x64_unite(&mut cls, cx, &dense, m, res, s);
                    }
                }
            }
        }
    }
    for b in 0usize..blocks.len() {
        for j in 0usize..blocks[b].jumps.len() {
            let jump = &blocks[b].jumps[j];
            for i in 0usize..jump.args.len() {
                if i < cx.blk_np[jump.to] {
                    if let Option::Some(s) = jump.args[i] {
                        x64_unite(&mut cls, cx, &dense, m, cx.blk_base[jump.to] + i, s);
                    }
                }
            }
        }
    }

    // Classes of one size that do not conflict take turns in one slot.
    let mut color: Vec<usize> = Vec::with_capacity(m);
    for _ in 0usize..m {
        color.push(m);
    }
    let mut slot_words: Vec<u64> = Vec::new();
    let mut slot_mem: Vec<Mem> = Vec::new();
    let mut taken = Bits::new(m, m);
    for d in 0usize..m {
        let r = cls.find(d);
        let words = tys.words(cx.slot_ty[vals[d]]);
        if color[r] == m {
            let mut pick = slot_words.len();
            for c in 0usize..slot_words.len() {
                if slot_words[c] == words && !taken.meets(c, &cls.members, r) {
                    pick = c;
                    break;
                }
            }
            if pick == slot_words.len() {
                slot_words.push(words);
                slot_mem.push(g.alloc(words));
            }
            taken.add(pick, &cls.conf, r);
            color[r] = pick;
        }
        let mem = slot_mem[color[r]];
        cx.slot_disp[vals[d]] = mem.disp;
    }
}
