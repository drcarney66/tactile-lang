//! What the functional model (`compiler/model/core_safety.tl`) proved while emitting its theorems,
//! recorded in `SpecElabCtx` so the safety walk does not prove it again. Only a theorem that was
//! recorded, and is therefore kernel-checked, commits anything. Also which `assert`s of law bodies
//! were proved (`compiler/model/spec_ast.tl`), so that none passes unchecked.

use lang::bool::bool;
use lang::drop::Drop;
use lang::int::{u32, u64, usize};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use term::arena::{FVarId, TermId};
use term::names::NameId;

/// The model of a function of another program of a `--file` run, defined before the calls to it
/// are read: its name and parameter types, ghost ones included, in source order.
pub struct LinkedModel {
    pub fid: u64,
    pub cic: NameId,
    pub params: Vec<TermId>,
}

impl Drop for LinkedModel {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let LinkedModel { fid, cic, params } = self;
        let _ = (fid, cic, params);
    }
}

/// The model `cic` of a function with `&mut` parameters returns its result, unless that is `()`,
/// then the final value of each parameter: the types of those, in that order.
pub struct MutModel {
    pub cic: NameId,
    pub outs: Vec<TermId>,
}

impl Drop for MutModel {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let MutModel { cic, outs } = self;
        let _ = (cic, outs);
    }
}

pub struct ModelProofs {
    /// Models of the functions of other programs that calls are linked to.
    pub linked: Vec<LinkedModel>,
    pub mut_models: Vec<MutModel>,
    /// Functions writing through `&mut` whose model could not be built (`FunId.raw()`).
    failed_models: Vec<u64>,
    /// Functions whose `ensures` the model proved in full (`FunId.raw()`).
    post: Vec<u64>,
    /// Loop heads `(fid, blk)` whose invariants the model proved preserved.
    loops: Vec<(u64, u32)>,
    /// Loop heads proven while a model is being built, committed with its theorem.
    pending: Vec<(u64, u32)>,
    /// Statement indices of the `assert`s proved in law bodies.
    asserts: Vec<usize>,
    /// `assert`s `(fid, index)` proved while a model is being built. Entry `k` marks the proof
    /// term that carries it with the literal `assert_marker(k)`.
    pend_pts: Vec<(u64, usize)>,
    /// `assert`s that some model evaluation could not prove.
    failed_pts: Vec<(u64, usize)>,
    /// `assert`s whose every model proof is part of a recorded theorem.
    model_pts: Vec<(u64, usize)>,
    /// Set by a driver that runs the safety walk after elaboration: an `ensures` the model does not
    /// prove (a write through `&mut`) is then the walk's to prove. Unset, such an `ensures` is
    /// refused.
    pub walker_follows: bool,
}

impl Drop for ModelProofs {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ModelProofs { linked, mut_models, failed_models, post, loops, pending, asserts, pend_pts, failed_pts, model_pts, walker_follows } = self;
        let _ = (linked, mut_models, failed_models, post, loops, pending, asserts, pend_pts, failed_pts, model_pts, walker_follows);
    }
}

/// The literal marking the proof of the `k`th pended `assert`.
pub fn assert_marker(k: usize) -> u64 {
    u64::MAX.wrapping_sub(k as u64)
}

fn has_pt(v: &Vec<(u64, usize)>, fid: u64, i: usize) -> bool {
    for k in 0usize..v.len() {
        if v[k].0 == fid && v[k].1 == i { return true; }
    }
    false
}

impl ModelProofs {
    pub fn new() -> ModelProofs {
        ModelProofs {
            linked: Vec::new(), mut_models: Vec::new(), failed_models: Vec::new(), post: Vec::new(), loops: Vec::new(), pending: Vec::new(), asserts: Vec::new(),
            pend_pts: Vec::new(), failed_pts: Vec::new(), model_pts: Vec::new(), walker_follows: false,
        }
    }

    pub fn model_failed(&self, fid: u64) -> bool {
        for i in 0usize..self.failed_models.len() {
            if self.failed_models[i] == fid { return true; }
        }
        false
    }

    pub fn fail_model(&mut self, fid: u64) with Alloc {
        self.failed_models.push(fid);
    }

    pub fn has_post(&self, fid: u64) -> bool {
        for i in 0usize..self.post.len() {
            if self.post[i] == fid { return true; }
        }
        false
    }

    pub fn has_loop(&self, fid: u64, blk: u32) -> bool {
        for i in 0usize..self.loops.len() {
            if self.loops[i].0 == fid && self.loops[i].1 == blk { return true; }
        }
        false
    }

    /// Did the model prove `assert` `i` of `fid` on every path it evaluated?
    pub fn has_assert(&self, fid: u64, i: usize) -> bool {
        has_pt(&self.model_pts, fid, i)
    }

    /// The position to pass to `commit` for the loops proven from here on.
    pub fn mark(&self) -> usize {
        self.pending.len()
    }

    /// The position to pass to `commit_asserts` for the `assert`s proven from here on.
    pub fn assert_mark(&self) -> usize {
        self.pend_pts.len()
    }

    pub fn pend_loop(&mut self, fid: u64, blk: u32) with Alloc {
        self.pending.push((fid, blk));
    }

    /// Pends `assert` `i` of `fid`; the result is the literal its proof term must carry.
    pub fn pend_assert(&mut self, fid: u64, i: usize) -> u64 with Alloc {
        let k = self.pend_pts.len();
        self.pend_pts.push((fid, i));
        assert_marker(k)
    }

    pub fn fail_assert(&mut self, fid: u64, i: usize) with Alloc {
        self.failed_pts.push((fid, i));
    }

    /// The `ensures` theorem of `fid` was recorded: it proves the post and the loops since `mark`.
    pub fn commit(&mut self, fid: u64, mark: usize) with Alloc {
        self.post.push(fid);
        for i in mark..self.pending.len() {
            let head = self.pending[i];
            if head.0 == fid { self.loops.push(head); }
        }
    }

    /// Commits the `assert`s of `fid` pended since `mark` whose every marker is in `found`, the
    /// markers of the recorded theorems, and which no evaluation failed to prove.
    pub fn commit_asserts(&mut self, fid: u64, mark: usize, found: &Vec<u64>) with Alloc {
        for k in mark..self.pend_pts.len() {
            let (f, i) = self.pend_pts[k];
            if f != fid || has_pt(&self.failed_pts, f, i) || has_pt(&self.model_pts, f, i) { continue; }
            let mut all = true;
            for j in mark..self.pend_pts.len() {
                if self.pend_pts[j].0 != f || self.pend_pts[j].1 != i { continue; }
                let m = assert_marker(j);
                let mut seen = false;
                for x in 0usize..found.len() {
                    if found[x] == m { seen = true; break; }
                }
                if !seen { all = false; break; }
            }
            if all { self.model_pts.push((f, i)); }
        }
    }

    /// Records the `assert` statement `sid` of a law body as proved. The returned `wrap_lets` entry
    /// makes the enclosing proof carry `pf : prop`, so every kernel checks it, used or not.
    pub fn checked_assert(&mut self, sid: usize, prop: TermId, pf: TermId) -> (FVarId, TermId, TermId)
        with Alloc
    {
        self.asserts.push(sid);
        (FVarId::from_raw(u32::MAX), prop, pf)
    }

    /// Records another proof construct of a law body as checked.
    pub fn note_checked(&mut self, mark: usize) with Alloc {
        self.asserts.push(mark);
    }

    pub fn checked_asserts(&self) -> &[usize] {
        self.asserts.as_slice()
    }

    /// Forgets the constructs recorded after the first `len`, which a discarded proof checked.
    pub fn truncate_checked(&mut self, len: usize) with Alloc {
        self.asserts.truncate(len);
    }
}
