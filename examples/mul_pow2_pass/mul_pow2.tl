//! Userland certified MIR optimization pass `MulPow2` (`examples/mul_pow2_pass/mul_pow2.tl`).
//!
//! Rewrites 64-bit wrapping multiplication by a power-of-two literal (`x.wrapping_mul(2^k)` or
//! `(2^k).wrapping_mul(x)`) into a 64-bit left shift (`x << k`), leaving checked multiplication
//! (`MirOpX::Chk`) untouched so overflow traps are never dropped. Each rewritten instruction cites
//! a proved `#[rule]` law (`std::num::mul_pow2_is_shl` or `pow2_mul_is_shl`) via `law_ref(..)` in
//! `SimWitness`, which the pass manager composes with sibling `Sim<MirMir>` passes.

use compiler::opt::fold::SimMirMir;
use door::types::DoorDiag;
use ir::dialect::{Bin, Dialect, PrimKey, Pt, Sg, W, tree_entries_sorted};
use ir::fun::{FunArena, Inst, Opnd, fun_has_inst};
use ir::pass::{Pass, PassErr, PassRow};
use ir::prog::MachIfaces;
use ir::witness::SimWitness;
use lang::bool::bool;
use lang::int::{u32, u64, usize};
use lang::reflect::law_ref;
use lang::result::Result;
use machine::mir::dialect::{MirD, MirOpX, MirValX};
use pcb::corelang::ext::Exts;
use pcb::corelang::trace::Oracle;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::Steps;
use std::num::mul_pow2_is_shl;
use tactics_api::attrs::rule;

/// Commuted strength-reduction rule `(1u64 << k).wrapping_mul(x) == (x << k)`, complementing
/// `std::num::mul_pow2_is_shl` (`x.wrapping_mul(1u64 << k) == (x << k)`).
#[rule]
pub law pow2_mul_is_shl(x: u64, k: u32)
    requires k < 64u32
    ensures (1u64 << k).wrapping_mul(x) == (x << k)
    by bv;

/// Checks strictly ascending block-ID order in `f.blocks`, discharging `tree_entries_sorted`.
fn blocks_sorted<D: Dialect>(f: &FunArena<D>) -> (ok: bool)
    ensures ok <==> tree_entries_sorted(f.blocks.view())
{
    let entries = f.blocks.as_slice();
    if entries.len() <= 1usize {
        return true;
    }
    for i in 1usize..entries.len()
        invariant forall a in 0..i, b in (a + 1)..i { entries[a].0 < entries[b].0 }
    {
        if !(entries[i - 1usize].0 < entries[i].0) {
            return false;
        }
    }
    true
}

/// Userland MIR pass rewriting wrapping 64-bit multiply by a power of two into a left shift.
///
/// Carries no `name(&self)` method: its manifest `[pipeline]` item path
/// (`mul_pow2_pass::mul_pow2::MulPow2`) is its identity.
pub struct MulPow2;

impl<Wo: Oracle, X: Exts> Pass<MirD<Wo, X>, MirD<Wo, X>> for MulPow2 {
    type C = SimMirMir<Wo, X>;

    fn run(
        &self,
        f: &FunArena<MirD<Wo, X>>,
        _ifaces: &MachIfaces,
    ) -> Result<(FunArena<MirD<Wo, X>>, SimWitness), PassErr> with PassRow {
        if !blocks_sorted(f) {
            return Result::Err(PassErr::new(
                String::from_str("mul_pow2_pass::mul_pow2::MulPow2"),
                DoorDiag::error(
                    String::from_str("unsorted-blocks"),
                    String::from_str("MIR FunArena.blocks must be strictly sorted by block ID"),
                ),
            ));
        }

        let mut out = f.clone();
        let mut w = SimWitness::identity(f);
        let shl_op = MirOpX::Wrap(Bin::Shl, W::W64, PrimKey::ArithWrap(Bin::Shl, Sg::U, W::W64));

        for pt in f.points()
            invariant tree_entries_sorted(out.blocks.view())
            invariant forall p: Pt { fun_has_inst(f, p) ==> fun_has_inst(&out, p) }
        {
            Steps::tick(1u64);
            let Inst::Op(MirOpX::Wrap(Bin::Mul, W::W64, _), args) = f.inst(pt) else {
                continue;
            };
            match args.as_slice() {
                [x, Opnd::Lit(MirValX::Word64(W::W64, k))] => {
                    if (*k).is_power_of_two() {
                        let shift = (*k).ilog2() as u64;
                        out.set(
                            pt,
                            Inst::Op(shl_op, Vec::from([x.clone(), Opnd::Lit(MirValX::u64_lit(shift))])),
                        );
                        w.rule(pt, law_ref(mul_pow2_is_shl));
                    }
                }
                [Opnd::Lit(MirValX::Word64(W::W64, k)), x] => {
                    if (*k).is_power_of_two() {
                        let shift = (*k).ilog2() as u64;
                        out.set(
                            pt,
                            Inst::Op(shl_op, Vec::from([x.clone(), Opnd::Lit(MirValX::u64_lit(shift))])),
                        );
                        w.rule(pt, law_ref(pow2_mul_is_shl));
                    }
                }
                _ => {}
            }
        }

        Result::Ok((out, w))
    }
}
