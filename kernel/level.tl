//! Stack-safe, hash-consed Lean 4 universe `Level` arena (`kernel/level.tl`).
//!
//! Preserves exact raw exported `LevelNode` syntax in `nodes[]` (for canonical
//! `encodeConstantInfo` hashing) alongside flattened sorted canonical `norm_atoms[]`
//! (`max_i (base_i + offset_i)` where each `base_i` is `0`, `Param`, or irreducible
//! `IMax(_, Param)`). Deep left-nested `Max` chains (1,500+ nodes) stay O(1) atoms per node
//! with zero recursion and zero stack overflow.

use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::Nat;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::hash::Hash;
use crate::spec::level::nat_max;

pub const LVL_ZERO: u32 = 0u32;

const INTERN_MAX_CHILD: u32 = 0x4000_0000u32;
const MAX_LEQ_SPLIT_DEPTH: u32 = 16u32;
const MAX_HASH_STEPS: usize = 1_048_576usize;

/// Raw Lean 4 universe level node preserving exact exported syntax for hashing.
#[derive(Copy, Clone, Eq, Hash)]
pub enum LevelNode {
    Zero,
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
    Param(u32),
}

/// Hash-consed universe level arena with parallel canonical normalized atom vectors.
pub struct LevelArena {
    pub nodes: Vec<LevelNode>,
    pub has_param: Vec<bool>,
    pub norm_atoms: Vec<Vec<(u32, u32)>>,
    pub intern: HashMap<u64, u32>,
}

impl Drop for LevelArena {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let LevelArena { nodes, has_param, norm_atoms, intern } = self;
        let _ = (nodes, has_param, norm_atoms, intern);
    }
}

fn intern_key(node: LevelNode) -> Option<u64> {
    match node {
        LevelNode::Zero => Option::Some(0u64),
        LevelNode::Succ(a) => Option::Some((1u64 << 61u32) | (a as u64)),
        LevelNode::Param(nid) => Option::Some((2u64 << 61u32) | (nid as u64)),
        LevelNode::Max(a, b) =>
            if a < INTERN_MAX_CHILD && b < INTERN_MAX_CHILD {
                Option::Some((3u64 << 61u32) | ((a as u64) << 30u32) | (b as u64))
            } else { Option::None },
        LevelNode::IMax(a, b) =>
            if a < INTERN_MAX_CHILD && b < INTERN_MAX_CHILD {
                Option::Some((4u64 << 61u32) | ((a as u64) << 30u32) | (b as u64))
            } else { Option::None },
    }
}

/// A copy of `atoms`: the checker does not tell the effects of cloning a tuple.
fn copy_atoms(atoms: &Vec<(u32, u32)>) -> Vec<(u32, u32)> with Alloc {
    let mut out: Vec<(u32, u32)> = Vec::with_capacity(atoms.len());
    for i in 0usize..atoms.len() {
        out.push(atoms[i]);
    }
    out
}

/// Node equality: `==` on a data-carrying enum would compare only its first word.
fn node_eq(a: LevelNode, b: LevelNode) -> bool {
    match a {
        LevelNode::Zero => match b { LevelNode::Zero => true, _ => false },
        LevelNode::Succ(x) => match b { LevelNode::Succ(y) => x == y, _ => false },
        LevelNode::Max(x, y) => match b { LevelNode::Max(u, v) => x == u && y == v, _ => false },
        LevelNode::IMax(x, y) => match b { LevelNode::IMax(u, v) => x == u && y == v, _ => false },
        LevelNode::Param(x) => match b { LevelNode::Param(y) => x == y, _ => false },
    }
}

fn max_u32(a: u32, b: u32) -> (r: u32)
    ensures (r as Nat) == nat_max(a as Nat, b as Nat)
        && (forall t: Nat { (a as Nat) <= t ==> (b as Nat) <= t ==> (r as Nat) <= t })
{
    if a >= b { a } else { b }
}

pub(crate) fn single_atom(base: u32, off: u32) -> (r: Vec<(u32, u32)>) with Alloc
    ensures r.view() == Seq::singleton((base, off))
        && crate::proofs::level_sound::eval_atoms_singleton_bridge(off) == 0
        && (base == LVL_ZERO ==>
            forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                crate::proofs::level_sound::eval_atoms(r.view(), nodes, ls) == (off as Nat)
            })
{
    let mut v: Vec<(u32, u32)> = Vec::with_capacity(1usize);
    v.push((base, off));
    v
}

fn vec_push_atom(mut v: Vec<(u32, u32)>, x: (u32, u32)) -> (r: Vec<(u32, u32)>) with Alloc
    ensures ((r.view() == v.view().push(x)
        && crate::proofs::level_sound::eval_atoms_snoc_bridge(v.view(), x) == 0)
        && crate::proofs::level_sound::eval_atoms_snoc_le_bridge(v.view(), x) == 0)
        && ((forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            crate::proofs::level_sound::eval_atoms(r.view(), nodes, ls)
                == nat_max(crate::proofs::level_sound::eval_atoms(v.view(), nodes, ls), crate::proofs::level_sound::eval_atom(x, nodes, ls))
        })
            && ((forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                crate::proofs::level_sound::eval_atoms(v.view(), nodes, ls) <= crate::proofs::level_sound::eval_atoms(r.view(), nodes, ls)
            })
                && (forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                    (x.1 as Nat) <= crate::proofs::level_sound::eval_atoms(r.view(), nodes, ls)
                })))
{
    v.push(x);
    v
}

fn slice_len_atoms(s: &[(u32, u32)]) -> (r: usize)
    ensures ((r as Nat) == s.view().len()
        && crate::proofs::level_sound::eval_atoms_from_bridge(s.view()) == 0)
        && ((forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            crate::proofs::level_sound::eval_atoms_from(0, s.view(), nodes, ls) == crate::proofs::level_sound::eval_atoms(s.view(), nodes, ls)
        })
            && ((forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                crate::proofs::level_sound::eval_atoms_from(s.view().len(), s.view(), nodes, ls) == 0
            })
                && (forall i: Nat {
                    i < s.view().len() ==>
                        forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                            crate::proofs::level_sound::eval_atoms_from(i, s.view(), nodes, ls)
                                == nat_max(crate::proofs::level_sound::eval_atom(s.view().index_at(i), nodes, ls), crate::proofs::level_sound::eval_atoms_from(i + 1, s.view(), nodes, ls))
                        }
                })))
{
    s.len()
}

fn nat_max_raw_hint() -> (r: u32)
    ensures ((r == 0u32
        && crate::proofs::level_sound::nat_max_alg_bridge() == 0)
        && ((forall a: Nat, b: Nat, c: Nat { nat_max(nat_max(a, b), c) == nat_max(a, nat_max(b, c)) })
            && ((forall a: Nat, b: Nat, c: Nat { nat_max(a, nat_max(b, c)) == nat_max(nat_max(a, b), c) })
                && (forall a: Nat, b: Nat, c: Nat { nat_max(a, nat_max(b, c)) == nat_max(b, nat_max(a, c)) }))))
        && (((forall a: Nat { nat_max(a, 0) == a })
            && (forall a: Nat { nat_max(0, a) == a }))
            && ((forall a: Nat, b: Nat { a <= b ==> nat_max(a, b) == b })
                && ((forall a: Nat, b: Nat { b <= a ==> nat_max(a, b) == a })
                    && (forall a: Nat, b: Nat, c: Nat, d: Nat { a <= c && b <= d ==> nat_max(a, b) <= nat_max(c, d) }))))
{
    0u32
}

fn nat_max_alg_hint() -> (r: u32)
    ensures ((r == 0u32
        && (forall a: Nat, b: Nat, c: Nat { nat_max(a, nat_max(b, c)) == nat_max(nat_max(a, b), c) }))
        && ((forall a: Nat { nat_max(a, 0) == a })
            && (forall a: Nat { nat_max(0, a) == a })))
        && ((((forall a: Nat, b: Nat { a <= b ==> nat_max(a, b) == b })
            && (forall a: Nat, b: Nat { b <= a ==> nat_max(a, b) == a }))
            && (forall a: Nat, b: Nat, c: Nat, d: Nat { a <= c && b <= d ==> nat_max(a, b) <= nat_max(c, d) }))
            && (((forall x: Nat, h: Nat, ta: Nat, tb: Nat {
                nat_max(x, nat_max(nat_max(h, ta), tb)) == nat_max(nat_max(x, h), nat_max(ta, tb))
            })
                && (forall x: Nat, h: Nat, ta: Nat, tb: Nat {
                    nat_max(x, nat_max(ta, nat_max(h, tb))) == nat_max(nat_max(x, h), nat_max(ta, tb))
                }))
                && (forall a: Nat, b: Nat, c: Nat, d: Nat {
                    nat_max(nat_max(a, b), nat_max(c, d)) == nat_max(nat_max(a, c), nat_max(b, d))
                })))
{
    let _raw = nat_max_raw_hint();
    assert(forall x: Nat, h: Nat, ta: Nat, tb: Nat {
        nat_max(x, nat_max(nat_max(h, ta), tb)) == nat_max(x, nat_max(h, nat_max(ta, tb)))
    });
    assert(forall x: Nat, h: Nat, ta: Nat, tb: Nat {
        nat_max(x, nat_max(nat_max(h, ta), tb)) == nat_max(nat_max(x, h), nat_max(ta, tb))
    });
    assert(forall x: Nat, h: Nat, ta: Nat, tb: Nat {
        nat_max(x, nat_max(ta, nat_max(h, tb))) == nat_max(x, nat_max(h, nat_max(ta, tb)))
    });
    assert(forall x: Nat, h: Nat, ta: Nat, tb: Nat {
        nat_max(x, nat_max(ta, nat_max(h, tb))) == nat_max(nat_max(x, h), nat_max(ta, tb))
    });
    assert(forall a: Nat, b: Nat, c: Nat, d: Nat {
        nat_max(nat_max(a, b), nat_max(c, d)) == nat_max(a, nat_max(b, nat_max(c, d)))
    });
    assert(forall a: Nat, b: Nat, c: Nat, d: Nat {
        nat_max(a, nat_max(b, nat_max(c, d))) == nat_max(a, nat_max(c, nat_max(b, d)))
    });
    assert(forall a: Nat, b: Nat, c: Nat, d: Nat {
        nat_max(nat_max(a, b), nat_max(c, d)) == nat_max(a, nat_max(c, nat_max(b, d)))
    });
    assert(forall a: Nat, b: Nat, c: Nat, d: Nat {
        nat_max(nat_max(a, b), nat_max(c, d)) == nat_max(nat_max(a, c), nat_max(b, d))
    });
    0u32
}

fn read_zero_offset(x: (u32, u32)) -> (r: u32)
    ensures r == x.1
        && crate::proofs::level_sound::eval_atom_zero_bridge(x) == 0
        && (x.0 == LVL_ZERO ==>
            forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                crate::proofs::level_sound::eval_atom(x, nodes, ls) == (r as Nat)
            })
{
    x.1
}

fn atom_le_hint(x: (u32, u32), y: (u32, u32)) -> (r: (u32, u32))
    requires x.0 == y.0 && x.1 <= y.1
    ensures r == y
        && crate::proofs::level_sound::eval_atom_mono_bridge(y.0, x.1, y.1) == 0
        && (forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            crate::proofs::level_sound::eval_atom((y.0, x.1), nodes, ls) <= crate::proofs::level_sound::eval_atom((y.0, y.1), nodes, ls)
        })
{
    y
}

fn max_same_base_atom(x: (u32, u32), y: (u32, u32)) -> (r: (u32, u32))
    requires x.0 == y.0
    ensures crate::proofs::level_sound::nat_max_alg_bridge() == 0
        && (forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            nat_max(crate::proofs::level_sound::eval_atom(x, nodes, ls), crate::proofs::level_sound::eval_atom(y, nodes, ls))
                == crate::proofs::level_sound::eval_atom(r, nodes, ls)
        })
{
    if x.1 >= y.1 {
        assert(y.0 == x.0);
        assert(y.1 <= x.1);
        atom_le_hint(y, x)
    } else {
        assert(x.0 == y.0);
        assert(x.1 <= y.1);
        atom_le_hint(x, y)
    }
}

/// Prepends `(LVL_ZERO, const_k)` before all elements of `nc`.
fn prepend_const_atom(nc: &[(u32, u32)], const_k: u32) -> (r: Vec<(u32, u32)>) with Alloc
    ensures forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        crate::proofs::level_sound::eval_atoms(r.view(), nodes, ls)
            == nat_max(const_k as Nat, crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls))
    }
{
    let _alg = nat_max_alg_hint();
    let n = slice_len_atoms(nc);
    let mut out: Vec<(u32, u32)> = Vec::with_capacity(n + 1usize);
    out = vec_push_atom(out, (LVL_ZERO, const_k));
    assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        crate::proofs::level_sound::eval_atoms(out.view(), nodes, ls) == (const_k as Nat)
    }) by crush([crate::proofs::level_sound::eval_atoms, crate::proofs::level_sound::eval_atom, nat_max]);
    let mut i: usize = 0usize;
    while i < n
        invariant (i as Nat) <= nc.view().len()
        invariant forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            nat_max(crate::proofs::level_sound::eval_atoms(out.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(i as Nat, nc.view(), nodes, ls))
                == nat_max(const_k as Nat, crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls))
        }
        decreases n - i
    {
        assert((i as Nat) < nc.view().len());
        assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            crate::proofs::level_sound::eval_atoms_from(i as Nat, nc.view(), nodes, ls)
                == nat_max(crate::proofs::level_sound::eval_atom(nc.view().index_at(i as Nat), nodes, ls), crate::proofs::level_sound::eval_atoms_from((i as Nat) + 1, nc.view(), nodes, ls))
        });
        assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            nat_max(crate::proofs::level_sound::eval_atoms(out.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(i as Nat, nc.view(), nodes, ls))
                == nat_max(
                    crate::proofs::level_sound::eval_atoms(out.view(), nodes, ls),
                    nat_max(crate::proofs::level_sound::eval_atom(nc.view().index_at(i as Nat), nodes, ls), crate::proofs::level_sound::eval_atoms_from((i as Nat) + 1, nc.view(), nodes, ls)),
                )
        });
        assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            nat_max(
                crate::proofs::level_sound::eval_atoms(out.view(), nodes, ls),
                nat_max(crate::proofs::level_sound::eval_atom(nc.view().index_at(i as Nat), nodes, ls), crate::proofs::level_sound::eval_atoms_from((i as Nat) + 1, nc.view(), nodes, ls)),
            ) == nat_max(const_k as Nat, crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls))
        });
        assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            nat_max(
                nat_max(crate::proofs::level_sound::eval_atoms(out.view(), nodes, ls), crate::proofs::level_sound::eval_atom(nc.view().index_at(i as Nat), nodes, ls)),
                crate::proofs::level_sound::eval_atoms_from((i as Nat) + 1, nc.view(), nodes, ls),
            ) == nat_max(
                crate::proofs::level_sound::eval_atoms(out.view(), nodes, ls),
                nat_max(crate::proofs::level_sound::eval_atom(nc.view().index_at(i as Nat), nodes, ls), crate::proofs::level_sound::eval_atoms_from((i as Nat) + 1, nc.view(), nodes, ls)),
            )
        });
        assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            nat_max(
                nat_max(crate::proofs::level_sound::eval_atoms(out.view(), nodes, ls), crate::proofs::level_sound::eval_atom(nc.view().index_at(i as Nat), nodes, ls)),
                crate::proofs::level_sound::eval_atoms_from((i as Nat) + 1, nc.view(), nodes, ls),
            ) == nat_max(const_k as Nat, crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls))
        });
        out = vec_push_atom(out, nc[i]);
        assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            nat_max(crate::proofs::level_sound::eval_atoms(out.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from((i as Nat) + 1, nc.view(), nodes, ls))
                == nat_max(const_k as Nat, crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls))
        });
        i += 1usize;
    }
    assert((i as Nat) == nc.view().len());
    assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        crate::proofs::level_sound::eval_atoms_from(i as Nat, nc.view(), nodes, ls) == 0
    });
    assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        nat_max(crate::proofs::level_sound::eval_atoms(out.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(i as Nat, nc.view(), nodes, ls))
            == nat_max(crate::proofs::level_sound::eval_atoms(out.view(), nodes, ls), 0)
    });
    assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        nat_max(crate::proofs::level_sound::eval_atoms(out.view(), nodes, ls), 0)
            == nat_max(const_k as Nat, crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls))
    });
    assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        nat_max(crate::proofs::level_sound::eval_atoms(out.view(), nodes, ls), 0)
            == crate::proofs::level_sound::eval_atoms(out.view(), nodes, ls)
    }) by crush([nat_max]);
    assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        crate::proofs::level_sound::eval_atoms(out.view(), nodes, ls)
            == nat_max(const_k as Nat, crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls))
    });
    out
}

/// Extracts an optional leading `(LVL_ZERO, c)` constant atom from `a`.
fn leading_const_one(a: &[(u32, u32)]) -> (r: (usize, u32))
    ensures ((r.0 as Nat) <= a.view().len()
        && (r.0 == 0usize ==> r.1 == 0u32))
        && (forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            nat_max(r.1 as Nat, crate::proofs::level_sound::eval_atoms_from(r.0 as Nat, a.view(), nodes, ls))
                == crate::proofs::level_sound::eval_atoms(a.view(), nodes, ls)
        })
{
    let _alg = nat_max_alg_hint();
    let la = slice_len_atoms(a);
    if la > 0usize {
        if a[0usize].0 == LVL_ZERO {
            let c = read_zero_offset(a[0usize]);
            assert(0 < a.view().len());
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                crate::proofs::level_sound::eval_atoms_from(0, a.view(), nodes, ls)
                    == nat_max(crate::proofs::level_sound::eval_atom(a.view().index_at(0), nodes, ls), crate::proofs::level_sound::eval_atoms_from(0 + 1, a.view(), nodes, ls))
            });
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                crate::proofs::level_sound::eval_atom(a.view().index_at(0), nodes, ls) == (c as Nat)
            });
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                nat_max(crate::proofs::level_sound::eval_atom(a.view().index_at(0), nodes, ls), crate::proofs::level_sound::eval_atoms_from(1, a.view(), nodes, ls))
                    == nat_max(c as Nat, crate::proofs::level_sound::eval_atoms_from(1, a.view(), nodes, ls))
            });
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                crate::proofs::level_sound::eval_atoms_from(0, a.view(), nodes, ls) == nat_max(c as Nat, crate::proofs::level_sound::eval_atoms_from(1, a.view(), nodes, ls))
            });
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                nat_max(c as Nat, crate::proofs::level_sound::eval_atoms_from(1, a.view(), nodes, ls)) == crate::proofs::level_sound::eval_atoms_from(0, a.view(), nodes, ls)
            });
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                nat_max(c as Nat, crate::proofs::level_sound::eval_atoms_from(1, a.view(), nodes, ls)) == crate::proofs::level_sound::eval_atoms(a.view(), nodes, ls)
            });
            return (1usize, c);
        }
    }
    assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        nat_max(0, crate::proofs::level_sound::eval_atoms_from(0, a.view(), nodes, ls)) == crate::proofs::level_sound::eval_atoms_from(0, a.view(), nodes, ls)
    });
    assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        nat_max(0, crate::proofs::level_sound::eval_atoms_from(0, a.view(), nodes, ls)) == crate::proofs::level_sound::eval_atoms(a.view(), nodes, ls)
    });
    (0usize, 0u32)
}

/// Appends remaining atoms `s[i0..]` onto `nc0`, preserving the `nat_max` fold and `max_nc_k` bound.
fn merge_append_tail(
    nc0: Vec<(u32, u32)>,
    max0: u32,
    s: &[(u32, u32)],
    i0: usize,
) -> (r: (Vec<(u32, u32)>, u32)) with Alloc
    requires (i0 as Nat) <= s.view().len()
    requires forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        (max0 as Nat) <= crate::proofs::level_sound::eval_atoms(nc0.view(), nodes, ls)
    }
    ensures (forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        crate::proofs::level_sound::eval_atoms(r.0.view(), nodes, ls)
            == nat_max(crate::proofs::level_sound::eval_atoms(nc0.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(i0 as Nat, s.view(), nodes, ls))
    })
        && (forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            (r.1 as Nat) <= crate::proofs::level_sound::eval_atoms(r.0.view(), nodes, ls)
        })
{
    let _alg = nat_max_alg_hint();
    let ls_len = slice_len_atoms(s);
    let ghost nc0_v = nc0.view();
    let mut nc = nc0;
    let mut max_nc_k = max0;
    let mut i = i0;
    while i < ls_len
        invariant (i as Nat) <= s.view().len()
        invariant forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            nat_max(crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(i as Nat, s.view(), nodes, ls))
                == nat_max(crate::proofs::level_sound::eval_atoms(nc0_v, nodes, ls), crate::proofs::level_sound::eval_atoms_from(i0 as Nat, s.view(), nodes, ls))
        }
        invariant forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            (max_nc_k as Nat) <= crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls)
        }
        decreases ls_len - i
    {
        assert((i as Nat) < s.view().len());
        assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            crate::proofs::level_sound::eval_atoms_from(i as Nat, s.view(), nodes, ls)
                == nat_max(crate::proofs::level_sound::eval_atom(s.view().index_at(i as Nat), nodes, ls), crate::proofs::level_sound::eval_atoms_from((i as Nat) + 1, s.view(), nodes, ls))
        });
        assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            nat_max(crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(i as Nat, s.view(), nodes, ls))
                == nat_max(
                    crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls),
                    nat_max(crate::proofs::level_sound::eval_atom(s.view().index_at(i as Nat), nodes, ls), crate::proofs::level_sound::eval_atoms_from((i as Nat) + 1, s.view(), nodes, ls)),
                )
        });
        assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            nat_max(
                crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls),
                nat_max(crate::proofs::level_sound::eval_atom(s.view().index_at(i as Nat), nodes, ls), crate::proofs::level_sound::eval_atoms_from((i as Nat) + 1, s.view(), nodes, ls)),
            ) == nat_max(crate::proofs::level_sound::eval_atoms(nc0_v, nodes, ls), crate::proofs::level_sound::eval_atoms_from(i0 as Nat, s.view(), nodes, ls))
        });
        assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            nat_max(
                crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls),
                nat_max(crate::proofs::level_sound::eval_atom(s.view().index_at(i as Nat), nodes, ls), crate::proofs::level_sound::eval_atoms_from((i as Nat) + 1, s.view(), nodes, ls)),
            ) == nat_max(
                nat_max(crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls), crate::proofs::level_sound::eval_atom(s.view().index_at(i as Nat), nodes, ls)),
                crate::proofs::level_sound::eval_atoms_from((i as Nat) + 1, s.view(), nodes, ls),
            )
        });
        assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            nat_max(
                nat_max(crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls), crate::proofs::level_sound::eval_atom(s.view().index_at(i as Nat), nodes, ls)),
                crate::proofs::level_sound::eval_atoms_from((i as Nat) + 1, s.view(), nodes, ls),
            ) == nat_max(crate::proofs::level_sound::eval_atoms(nc0_v, nodes, ls), crate::proofs::level_sound::eval_atoms_from(i0 as Nat, s.view(), nodes, ls))
        });
        let ki = s[i].1;
        let old_max = max_nc_k;
        max_nc_k = max_u32(old_max, ki);
        nc = vec_push_atom(nc, s[i]);
        assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            nat_max(crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from((i as Nat) + 1, s.view(), nodes, ls))
                == nat_max(crate::proofs::level_sound::eval_atoms(nc0_v, nodes, ls), crate::proofs::level_sound::eval_atoms_from(i0 as Nat, s.view(), nodes, ls))
        });
        assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            (old_max as Nat) <= crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls)
        });
        assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            (max_nc_k as Nat) <= crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls)
        });
        i += 1usize;
    }
    assert((i as Nat) == s.view().len());
    assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        crate::proofs::level_sound::eval_atoms_from(i as Nat, s.view(), nodes, ls) == 0
    });
    assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        nat_max(crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(i as Nat, s.view(), nodes, ls))
            == nat_max(crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls), 0)
    });
    assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        nat_max(crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls), 0)
            == nat_max(crate::proofs::level_sound::eval_atoms(nc0_v, nodes, ls), crate::proofs::level_sound::eval_atoms_from(i0 as Nat, s.view(), nodes, ls))
    });
    assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        nat_max(crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls), 0) == crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls)
    });
    assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls)
            == nat_max(crate::proofs::level_sound::eval_atoms(nc0_v, nodes, ls), crate::proofs::level_sound::eval_atoms_from(i0 as Nat, s.view(), nodes, ls))
    });
    (nc, max_nc_k)
}

/// Two-pointer sorted merge of suffixes `a[ia0..]` and `b[ib0..]`, returning `(merged, max_offset)`.
fn merge_atoms_common(
    a: &[(u32, u32)],
    ia0: usize,
    b: &[(u32, u32)],
    ib0: usize,
) -> (r: (Vec<(u32, u32)>, u32)) with Alloc
    requires (ia0 as Nat) <= a.view().len()
    requires (ib0 as Nat) <= b.view().len()
    ensures (forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        crate::proofs::level_sound::eval_atoms(r.0.view(), nodes, ls)
            == nat_max(crate::proofs::level_sound::eval_atoms_from(ia0 as Nat, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib0 as Nat, b.view(), nodes, ls))
    })
        && (forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            (r.1 as Nat) <= crate::proofs::level_sound::eval_atoms(r.0.view(), nodes, ls)
        })
{
    let _alg = nat_max_alg_hint();
    let la = slice_len_atoms(a);
    let lb = slice_len_atoms(b);
    let mut ia = ia0;
    let mut ib = ib0;
    let mut nc: Vec<(u32, u32)> = Vec::with_capacity((la - ia) + (lb - ib));
    let mut max_nc_k: u32 = 0u32;
    assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls) == 0
    }) by crush([crate::proofs::level_sound::eval_atoms]);
    assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        nat_max(
            crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls),
            nat_max(crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls)),
        ) == nat_max(crate::proofs::level_sound::eval_atoms_from(ia0 as Nat, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib0 as Nat, b.view(), nodes, ls))
    });
    while ia < la && ib < lb
        invariant (ia as Nat) <= a.view().len()
        invariant (ib as Nat) <= b.view().len()
        invariant forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            nat_max(
                crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls),
                nat_max(crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls)),
            ) == nat_max(crate::proofs::level_sound::eval_atoms_from(ia0 as Nat, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib0 as Nat, b.view(), nodes, ls))
        }
        invariant forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            (max_nc_k as Nat) <= crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls)
        }
        decreases ((la as Nat) - (ia as Nat)) + ((lb as Nat) - (ib as Nat))
    {
        let ba = a[ia].0;
        let ka = a[ia].1;
        let bb = b[ib].0;
        let kb = b[ib].1;
        if ba < bb {
            assert((ia as Nat) < a.view().len());
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls)
                    == nat_max(crate::proofs::level_sound::eval_atom(a.view().index_at(ia as Nat), nodes, ls), crate::proofs::level_sound::eval_atoms_from((ia as Nat) + 1, a.view(), nodes, ls))
            });
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                nat_max(
                    crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls),
                    nat_max(crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls)),
                ) == nat_max(
                    crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls),
                    nat_max(
                        nat_max(crate::proofs::level_sound::eval_atom(a.view().index_at(ia as Nat), nodes, ls), crate::proofs::level_sound::eval_atoms_from((ia as Nat) + 1, a.view(), nodes, ls)),
                        crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls),
                    ),
                )
            });
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                nat_max(
                    crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls),
                    nat_max(
                        nat_max(crate::proofs::level_sound::eval_atom(a.view().index_at(ia as Nat), nodes, ls), crate::proofs::level_sound::eval_atoms_from((ia as Nat) + 1, a.view(), nodes, ls)),
                        crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls),
                    ),
                ) == nat_max(crate::proofs::level_sound::eval_atoms_from(ia0 as Nat, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib0 as Nat, b.view(), nodes, ls))
            });
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                nat_max(
                    crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls),
                    nat_max(
                        nat_max(crate::proofs::level_sound::eval_atom(a.view().index_at(ia as Nat), nodes, ls), crate::proofs::level_sound::eval_atoms_from((ia as Nat) + 1, a.view(), nodes, ls)),
                        crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls),
                    ),
                ) == nat_max(
                    nat_max(crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls), crate::proofs::level_sound::eval_atom(a.view().index_at(ia as Nat), nodes, ls)),
                    nat_max(crate::proofs::level_sound::eval_atoms_from((ia as Nat) + 1, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls)),
                )
            });
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                nat_max(
                    nat_max(crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls), crate::proofs::level_sound::eval_atom(a.view().index_at(ia as Nat), nodes, ls)),
                    nat_max(crate::proofs::level_sound::eval_atoms_from((ia as Nat) + 1, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls)),
                ) == nat_max(crate::proofs::level_sound::eval_atoms_from(ia0 as Nat, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib0 as Nat, b.view(), nodes, ls))
            });
            let old_max = max_nc_k;
            max_nc_k = max_u32(old_max, ka);
            nc = vec_push_atom(nc, a[ia]);
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                nat_max(
                    crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls),
                    nat_max(crate::proofs::level_sound::eval_atoms_from((ia as Nat) + 1, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls)),
                ) == nat_max(crate::proofs::level_sound::eval_atoms_from(ia0 as Nat, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib0 as Nat, b.view(), nodes, ls))
            });
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                (old_max as Nat) <= crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls)
            });
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                (max_nc_k as Nat) <= crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls)
            });
            assert((la as Nat) - ((ia as Nat) + 1) < (la as Nat) - (ia as Nat));
            ia += 1usize;
        } else if bb < ba {
            assert((ib as Nat) < b.view().len());
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls)
                    == nat_max(crate::proofs::level_sound::eval_atom(b.view().index_at(ib as Nat), nodes, ls), crate::proofs::level_sound::eval_atoms_from((ib as Nat) + 1, b.view(), nodes, ls))
            });
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                nat_max(
                    crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls),
                    nat_max(crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls)),
                ) == nat_max(
                    crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls),
                    nat_max(
                        crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls),
                        nat_max(crate::proofs::level_sound::eval_atom(b.view().index_at(ib as Nat), nodes, ls), crate::proofs::level_sound::eval_atoms_from((ib as Nat) + 1, b.view(), nodes, ls)),
                    ),
                )
            });
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                nat_max(
                    crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls),
                    nat_max(
                        crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls),
                        nat_max(crate::proofs::level_sound::eval_atom(b.view().index_at(ib as Nat), nodes, ls), crate::proofs::level_sound::eval_atoms_from((ib as Nat) + 1, b.view(), nodes, ls)),
                    ),
                ) == nat_max(crate::proofs::level_sound::eval_atoms_from(ia0 as Nat, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib0 as Nat, b.view(), nodes, ls))
            });
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                nat_max(
                    crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls),
                    nat_max(
                        crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls),
                        nat_max(crate::proofs::level_sound::eval_atom(b.view().index_at(ib as Nat), nodes, ls), crate::proofs::level_sound::eval_atoms_from((ib as Nat) + 1, b.view(), nodes, ls)),
                    ),
                ) == nat_max(
                    nat_max(crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls), crate::proofs::level_sound::eval_atom(b.view().index_at(ib as Nat), nodes, ls)),
                    nat_max(crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from((ib as Nat) + 1, b.view(), nodes, ls)),
                )
            });
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                nat_max(
                    nat_max(crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls), crate::proofs::level_sound::eval_atom(b.view().index_at(ib as Nat), nodes, ls)),
                    nat_max(crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from((ib as Nat) + 1, b.view(), nodes, ls)),
                ) == nat_max(crate::proofs::level_sound::eval_atoms_from(ia0 as Nat, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib0 as Nat, b.view(), nodes, ls))
            });
            let old_max = max_nc_k;
            max_nc_k = max_u32(old_max, kb);
            nc = vec_push_atom(nc, b[ib]);
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                nat_max(
                    crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls),
                    nat_max(crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from((ib as Nat) + 1, b.view(), nodes, ls)),
                ) == nat_max(crate::proofs::level_sound::eval_atoms_from(ia0 as Nat, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib0 as Nat, b.view(), nodes, ls))
            });
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                (old_max as Nat) <= crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls)
            });
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                (max_nc_k as Nat) <= crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls)
            });
            assert((lb as Nat) - ((ib as Nat) + 1) < (lb as Nat) - (ib as Nat));
            ib += 1usize;
        } else {
            assert(ba == bb);
            assert((ia as Nat) < a.view().len() && (ib as Nat) < b.view().len());
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls)
                    == nat_max(crate::proofs::level_sound::eval_atom(a.view().index_at(ia as Nat), nodes, ls), crate::proofs::level_sound::eval_atoms_from((ia as Nat) + 1, a.view(), nodes, ls))
            });
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls)
                    == nat_max(crate::proofs::level_sound::eval_atom(b.view().index_at(ib as Nat), nodes, ls), crate::proofs::level_sound::eval_atoms_from((ib as Nat) + 1, b.view(), nodes, ls))
            });
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                nat_max(crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls))
                    == nat_max(
                        nat_max(crate::proofs::level_sound::eval_atom(a.view().index_at(ia as Nat), nodes, ls), crate::proofs::level_sound::eval_atoms_from((ia as Nat) + 1, a.view(), nodes, ls)),
                        nat_max(crate::proofs::level_sound::eval_atom(b.view().index_at(ib as Nat), nodes, ls), crate::proofs::level_sound::eval_atoms_from((ib as Nat) + 1, b.view(), nodes, ls)),
                    )
            });
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                nat_max(
                    nat_max(crate::proofs::level_sound::eval_atom(a.view().index_at(ia as Nat), nodes, ls), crate::proofs::level_sound::eval_atoms_from((ia as Nat) + 1, a.view(), nodes, ls)),
                    nat_max(crate::proofs::level_sound::eval_atom(b.view().index_at(ib as Nat), nodes, ls), crate::proofs::level_sound::eval_atoms_from((ib as Nat) + 1, b.view(), nodes, ls)),
                ) == nat_max(
                    nat_max(crate::proofs::level_sound::eval_atom(a.view().index_at(ia as Nat), nodes, ls), crate::proofs::level_sound::eval_atom(b.view().index_at(ib as Nat), nodes, ls)),
                    nat_max(crate::proofs::level_sound::eval_atoms_from((ia as Nat) + 1, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from((ib as Nat) + 1, b.view(), nodes, ls)),
                )
            });
            let chosen = max_same_base_atom(a[ia], b[ib]);
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                nat_max(
                    nat_max(crate::proofs::level_sound::eval_atom(a.view().index_at(ia as Nat), nodes, ls), crate::proofs::level_sound::eval_atom(b.view().index_at(ib as Nat), nodes, ls)),
                    nat_max(crate::proofs::level_sound::eval_atoms_from((ia as Nat) + 1, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from((ib as Nat) + 1, b.view(), nodes, ls)),
                ) == nat_max(
                    crate::proofs::level_sound::eval_atom(chosen, nodes, ls),
                    nat_max(crate::proofs::level_sound::eval_atoms_from((ia as Nat) + 1, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from((ib as Nat) + 1, b.view(), nodes, ls)),
                )
            });
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                nat_max(crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls))
                    == nat_max(
                        crate::proofs::level_sound::eval_atom(chosen, nodes, ls),
                        nat_max(crate::proofs::level_sound::eval_atoms_from((ia as Nat) + 1, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from((ib as Nat) + 1, b.view(), nodes, ls)),
                    )
            });
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                nat_max(
                    crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls),
                    nat_max(crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls)),
                ) == nat_max(
                    crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls),
                    nat_max(
                        crate::proofs::level_sound::eval_atom(chosen, nodes, ls),
                        nat_max(crate::proofs::level_sound::eval_atoms_from((ia as Nat) + 1, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from((ib as Nat) + 1, b.view(), nodes, ls)),
                    ),
                )
            });
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                nat_max(
                    crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls),
                    nat_max(
                        crate::proofs::level_sound::eval_atom(chosen, nodes, ls),
                        nat_max(crate::proofs::level_sound::eval_atoms_from((ia as Nat) + 1, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from((ib as Nat) + 1, b.view(), nodes, ls)),
                    ),
                ) == nat_max(crate::proofs::level_sound::eval_atoms_from(ia0 as Nat, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib0 as Nat, b.view(), nodes, ls))
            });
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                nat_max(
                    crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls),
                    nat_max(
                        crate::proofs::level_sound::eval_atom(chosen, nodes, ls),
                        nat_max(crate::proofs::level_sound::eval_atoms_from((ia as Nat) + 1, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from((ib as Nat) + 1, b.view(), nodes, ls)),
                    ),
                ) == nat_max(
                    nat_max(crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls), crate::proofs::level_sound::eval_atom(chosen, nodes, ls)),
                    nat_max(crate::proofs::level_sound::eval_atoms_from((ia as Nat) + 1, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from((ib as Nat) + 1, b.view(), nodes, ls)),
                )
            });
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                nat_max(
                    nat_max(crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls), crate::proofs::level_sound::eval_atom(chosen, nodes, ls)),
                    nat_max(crate::proofs::level_sound::eval_atoms_from((ia as Nat) + 1, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from((ib as Nat) + 1, b.view(), nodes, ls)),
                ) == nat_max(crate::proofs::level_sound::eval_atoms_from(ia0 as Nat, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib0 as Nat, b.view(), nodes, ls))
            });
            let old_max = max_nc_k;
            max_nc_k = max_u32(old_max, chosen.1);
            nc = vec_push_atom(nc, chosen);
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                nat_max(
                    crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls),
                    nat_max(crate::proofs::level_sound::eval_atoms_from((ia as Nat) + 1, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from((ib as Nat) + 1, b.view(), nodes, ls)),
                ) == nat_max(crate::proofs::level_sound::eval_atoms_from(ia0 as Nat, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib0 as Nat, b.view(), nodes, ls))
            });
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                (old_max as Nat) <= crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls)
            });
            assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                (max_nc_k as Nat) <= crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls)
            });
            assert((la as Nat) - ((ia as Nat) + 1) < (la as Nat) - (ia as Nat));
            assert((lb as Nat) - ((ib as Nat) + 1) < (lb as Nat) - (ib as Nat));
            assert(((la as Nat) - ((ia as Nat) + 1)) + ((lb as Nat) - ((ib as Nat) + 1))
                < ((la as Nat) - (ia as Nat)) + ((lb as Nat) - ((ib as Nat) + 1)));
            assert(((la as Nat) - (ia as Nat)) + ((lb as Nat) - ((ib as Nat) + 1))
                < ((la as Nat) - (ia as Nat)) + ((lb as Nat) - (ib as Nat)));
            assert(((la as Nat) - ((ia as Nat) + 1)) + ((lb as Nat) - ((ib as Nat) + 1))
                < ((la as Nat) - (ia as Nat)) + ((lb as Nat) - (ib as Nat)));
            ia += 1usize;
            ib += 1usize;
        }
    }
    if ia < la {
        assert((ib as Nat) == b.view().len());
        assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls) == 0
        });
        assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            nat_max(crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls))
                == nat_max(crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls), 0)
        });
        assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            nat_max(crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls), 0)
                == crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls)
        });
        assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            nat_max(crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls))
                == crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls)
        });
        assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            nat_max(
                crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls),
                nat_max(crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls)),
            ) == nat_max(crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls))
        });
        assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            nat_max(crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls))
                == nat_max(crate::proofs::level_sound::eval_atoms_from(ia0 as Nat, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib0 as Nat, b.view(), nodes, ls))
        });
        let res = merge_append_tail(nc, max_nc_k, a, ia);
        return res;
    }
    assert((ia as Nat) == a.view().len());
    assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls) == 0
    });
    assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        nat_max(crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls))
            == nat_max(0, crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls))
    });
    assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        nat_max(0, crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls))
            == crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls)
    });
    assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        nat_max(crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls))
            == crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls)
    });
    assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        nat_max(
            crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls),
            nat_max(crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls)),
        ) == nat_max(crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls))
    });
    assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        nat_max(crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls))
            == nat_max(crate::proofs::level_sound::eval_atoms_from(ia0 as Nat, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib0 as Nat, b.view(), nodes, ls))
    });
    let res = merge_append_tail(nc, max_nc_k, b, ib);
    res
}

/// Finalizes a merged non-constant atom vector `nc` with leading constant offset `const_k`.
fn finalize_merged_atoms(
    nc: Vec<(u32, u32)>,
    max_nc_k: u32,
    const_k: u32,
) -> (r: Vec<(u32, u32)>) with Alloc
    requires forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        (max_nc_k as Nat) <= crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls)
    }
    ensures forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        crate::proofs::level_sound::eval_atoms(r.view(), nodes, ls)
            == nat_max(const_k as Nat, crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls))
    }
{
    let nc_len = slice_len_atoms(nc.as_slice());
    if nc_len == 0usize {
        assert(nc.view().len() == 0);
        assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            crate::proofs::level_sound::eval_atoms_from(nc.view().len(), nc.view(), nodes, ls) == crate::proofs::level_sound::eval_atoms_from(0, nc.view(), nodes, ls)
        });
        assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            crate::proofs::level_sound::eval_atoms_from(0, nc.view(), nodes, ls) == 0
        });
        assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls) == 0
        });
        assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            nat_max(const_k as Nat, crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls)) == nat_max(const_k as Nat, 0)
        });
        assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            nat_max(const_k as Nat, 0) == (const_k as Nat)
        }) by crush([nat_max]);
        assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            nat_max(const_k as Nat, crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls)) == (const_k as Nat)
        });
        let r0 = single_atom(LVL_ZERO, const_k);
        assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            crate::proofs::level_sound::eval_atoms(r0.view(), nodes, ls) == (const_k as Nat)
        });
        return r0;
    }
    if const_k > max_nc_k {
        let res = prepend_const_atom(nc.as_slice(), const_k);
        return res;
    }
    assert((const_k as Nat) <= (max_nc_k as Nat));
    assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        (const_k as Nat) <= crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls)
    });
    assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        nat_max(const_k as Nat, crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls)) == crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls)
    }) by crush([nat_max]);
    nc
}

/// Merges two canonical sorted `(base, offset)` slices, taking `max` offset on shared bases and
/// dropping any `(0, c)` subsumed by a non-zero base with `offset >= c`.
pub(crate) fn merge_atoms(a: &[(u32, u32)], b: &[(u32, u32)]) -> (r: Vec<(u32, u32)>) with Alloc
    ensures forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        crate::proofs::level_sound::eval_atoms(r.view(), nodes, ls)
            == nat_max(crate::proofs::level_sound::eval_atoms(a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms(b.view(), nodes, ls))
    }
{
    let _alg = nat_max_alg_hint();
    let lca = leading_const_one(a);
    let lcb = leading_const_one(b);
    let ia = lca.0;
    let ib = lcb.0;
    let a_c = lca.1;
    let b_c = lcb.1;
    let const_k = max_u32(a_c, b_c);
    let merged = merge_atoms_common(a, ia, b, ib);
    let nc = merged.0;
    let max_nc_k = merged.1;
    assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        nat_max(const_k as Nat, crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls))
            == nat_max(nat_max(a_c as Nat, b_c as Nat), crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls))
    });
    assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        nat_max(nat_max(a_c as Nat, b_c as Nat), crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls))
            == nat_max(
                nat_max(a_c as Nat, b_c as Nat),
                nat_max(crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls)),
            )
    });
    assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        nat_max(const_k as Nat, crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls))
            == nat_max(
                nat_max(a_c as Nat, b_c as Nat),
                nat_max(crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls)),
            )
    });
    assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        nat_max(
            nat_max(a_c as Nat, b_c as Nat),
            nat_max(crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls)),
        ) == nat_max(
            nat_max(a_c as Nat, crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls)),
            nat_max(b_c as Nat, crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls)),
        )
    });
    assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        nat_max(const_k as Nat, crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls))
            == nat_max(
                nat_max(a_c as Nat, crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls)),
                nat_max(b_c as Nat, crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls)),
            )
    });
    assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        nat_max(
            nat_max(a_c as Nat, crate::proofs::level_sound::eval_atoms_from(ia as Nat, a.view(), nodes, ls)),
            nat_max(b_c as Nat, crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls)),
        ) == nat_max(crate::proofs::level_sound::eval_atoms(a.view(), nodes, ls), nat_max(b_c as Nat, crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls)))
    });
    assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        nat_max(const_k as Nat, crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls))
            == nat_max(crate::proofs::level_sound::eval_atoms(a.view(), nodes, ls), nat_max(b_c as Nat, crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls)))
    });
    assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        nat_max(crate::proofs::level_sound::eval_atoms(a.view(), nodes, ls), nat_max(b_c as Nat, crate::proofs::level_sound::eval_atoms_from(ib as Nat, b.view(), nodes, ls)))
            == nat_max(crate::proofs::level_sound::eval_atoms(a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms(b.view(), nodes, ls))
    });
    assert(forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
        nat_max(const_k as Nat, crate::proofs::level_sound::eval_atoms(nc.view(), nodes, ls))
            == nat_max(crate::proofs::level_sound::eval_atoms(a.view(), nodes, ls), crate::proofs::level_sound::eval_atoms(b.view(), nodes, ls))
    });
    let res = finalize_merged_atoms(nc, max_nc_k, const_k);
    res
}

pub(crate) fn atoms_eq(a: &[(u32, u32)], b: &[(u32, u32)]) -> (r: bool)
    ensures r <==> crate::proofs::level_sound::atoms_eq_spec(a.view(), b.view())
{
    if a.len() != b.len() {
        assert(!(a.view().len() == b.view().len()
            && (forall k: Nat { k < a.view().len() ==> a.view().index_at(k).0 == b.view().index_at(k).0 })
            && (forall k: Nat { k < a.view().len() ==> a.view().index_at(k).1 == b.view().index_at(k).1 })));
        assert(!crate::proofs::level_sound::atoms_eq_spec(a.view(), b.view()));
        return false;
    }
    for i in 0usize..a.len()
        invariant (i as Nat) <= a.view().len()
        invariant forall k: Nat { k < (i as Nat) ==> a.view().index_at(k).0 == b.view().index_at(k).0 }
        invariant forall k: Nat { k < (i as Nat) ==> a.view().index_at(k).1 == b.view().index_at(k).1 }
    {
        if a[i].0 != b[i].0 {
            assert(!(a.view().len() == b.view().len()
                && (forall k: Nat { k < a.view().len() ==> a.view().index_at(k).0 == b.view().index_at(k).0 })
                && (forall k: Nat { k < a.view().len() ==> a.view().index_at(k).1 == b.view().index_at(k).1 })));
            assert(!crate::proofs::level_sound::atoms_eq_spec(a.view(), b.view()));
            return false;
        }
        if a[i].1 != b[i].1 {
            assert(!(a.view().len() == b.view().len()
                && (forall k: Nat { k < a.view().len() ==> a.view().index_at(k).0 == b.view().index_at(k).0 })
                && (forall k: Nat { k < a.view().len() ==> a.view().index_at(k).1 == b.view().index_at(k).1 })));
            assert(!crate::proofs::level_sound::atoms_eq_spec(a.view(), b.view()));
            return false;
        }
    }
    true
}

fn atom_dom_fast(atom: (u32, u32), b: &[(u32, u32)]) -> (r: bool)
    ensures r <==> crate::proofs::level_sound::atom_dominated_by(atom, b.view())
{
    let ba = atom.0;
    let ka = atom.1;
    if ba == LVL_ZERO {
        for j in 0usize..b.len()
            invariant (j as Nat) <= b.view().len()
            invariant forall m: Nat { m < (j as Nat) ==> b.view().index_at(m).1 < atom.1 }
        {
            if ka <= b[j].1 {
                assert(exists m: Nat {
                    m < b.view().len()
                        && (if atom.0 == LVL_ZERO {
                            atom.1 <= b.view().index_at(m).1
                        } else {
                            b.view().index_at(m).0 == atom.0 && atom.1 <= b.view().index_at(m).1
                        })
                });
                assert(crate::proofs::level_sound::atom_dominated_by(atom, b.view()));
                return true;
            }
        }
        assert(forall m: Nat { m < b.view().len() ==> b.view().index_at(m).1 < atom.1 });
        assert(!(exists m: Nat {
            m < b.view().len()
                && (if atom.0 == LVL_ZERO {
                    atom.1 <= b.view().index_at(m).1
                } else {
                    b.view().index_at(m).0 == atom.0 && atom.1 <= b.view().index_at(m).1
                })
        }));
        assert(!crate::proofs::level_sound::atom_dominated_by(atom, b.view()));
        false
    } else {
        for j in 0usize..b.len()
            invariant (j as Nat) <= b.view().len()
            invariant forall m: Nat {
                m < (j as Nat) ==> (b.view().index_at(m).0 < atom.0
                    || atom.0 < b.view().index_at(m).0
                    || b.view().index_at(m).1 < atom.1)
            }
        {
            if b[j].0 < ba {
            } else if ba < b[j].0 {
            } else if ka <= b[j].1 {
                assert(b.view().index_at(j as Nat).0 == atom.0);
                assert(exists m: Nat {
                    m < b.view().len()
                        && (if atom.0 == LVL_ZERO {
                            atom.1 <= b.view().index_at(m).1
                        } else {
                            b.view().index_at(m).0 == atom.0 && atom.1 <= b.view().index_at(m).1
                        })
                });
                assert(crate::proofs::level_sound::atom_dominated_by(atom, b.view()));
                return true;
            }
        }
        assert(forall m: Nat {
            m < b.view().len() ==> (b.view().index_at(m).0 < atom.0
                || atom.0 < b.view().index_at(m).0
                || b.view().index_at(m).1 < atom.1)
        });
        assert(!(exists m: Nat {
            m < b.view().len()
                && (if atom.0 == LVL_ZERO {
                    atom.1 <= b.view().index_at(m).1
                } else {
                    b.view().index_at(m).0 == atom.0 && atom.1 <= b.view().index_at(m).1
                })
        }));
        assert(!crate::proofs::level_sound::atom_dominated_by(atom, b.view()));
        false
    }
}

pub(crate) fn atoms_leq_fast(a: &[(u32, u32)], b: &[(u32, u32)]) -> (r: bool)
    ensures r <==> crate::proofs::level_sound::atoms_leq_fast_spec(a.view(), b.view())
{
    for i in 0usize..a.len()
        invariant (i as Nat) <= a.view().len()
        invariant forall k: Nat { k < (i as Nat) ==> crate::proofs::level_sound::atom_dominated_by(a.view().index_at(k), b.view()) }
    {
        let ok = atom_dom_fast(a[i], b);
        if !ok {
            assert(!crate::proofs::level_sound::atom_dominated_by(a.view().index_at(i as Nat), b.view()));
            assert(!(forall k: Nat { k < a.view().len() ==> crate::proofs::level_sound::atom_dominated_by(a.view().index_at(k), b.view()) }));
            assert(!crate::proofs::level_sound::atoms_leq_fast_spec(a.view(), b.view()));
            return false;
        }
        assert(crate::proofs::level_sound::atom_dominated_by(a.view().index_at(i as Nat), b.view()));
    }
    assert(forall k: Nat { k < a.view().len() ==> crate::proofs::level_sound::atom_dominated_by(a.view().index_at(k), b.view()) });
    assert(crate::proofs::level_sound::atoms_leq_fast_spec(a.view(), b.view()));
    true
}

fn push_u32_le(out: &mut Vec<u8>, v: u32) with Alloc {
    out.push(u8::truncate(v & 0xffu32));
    out.push(u8::truncate((v >> 8u32) & 0xffu32));
    out.push(u8::truncate((v >> 16u32) & 0xffu32));
    out.push(u8::truncate((v >> 24u32) & 0xffu32));
}

fn find_param_idx(param_nids: &[u32], nid: u32) -> Option<u32> {
    for i in 0usize..param_nids.len() {
        if param_nids[i] == nid { return Option::Some(u32::truncate(i)); }
    }
    Option::None
}

impl LevelArena {
    pub fn new() -> LevelArena with Alloc {
        let mut nodes: Vec<LevelNode> = Vec::with_capacity(64usize);
        let mut has_param: Vec<bool> = Vec::with_capacity(64usize);
        let mut norm_atoms: Vec<Vec<(u32, u32)>> = Vec::with_capacity(64usize);
        let mut intern: HashMap<u64, u32> = HashMap::new();
        nodes.push(LevelNode::Zero);
        has_param.push(false);
        norm_atoms.push(single_atom(LVL_ZERO, 0u32));
        intern.insert(0u64, LVL_ZERO);
        LevelArena { nodes, has_param, norm_atoms, intern }
    }

    fn lookup_intern(&self, node: LevelNode) -> Option<u32> {
        if let Option::Some(k) = intern_key(node) {
            if let Option::Some(id_ref) = self.intern.get(&k) {
                let id = *id_ref;
                if (id as usize) < self.nodes.len() && node_eq(self.nodes[id as usize], node) {
                    return Option::Some(id);
                }
            }
        }
        Option::None
    }

    /// Appends one node to each of the three parallel vectors.
    fn push_node(&mut self, node: LevelNode, hp: bool, atoms: Vec<(u32, u32)>) -> (r: u32) with Alloc
        ensures self.nodes.len() - 1usize == old(self).nodes.len()
        ensures self.nodes.len() > old(self).nodes.len()
        ensures self.has_param.len() - 1usize == old(self).has_param.len()
        ensures self.norm_atoms.len() - 1usize == old(self).norm_atoms.len()
        ensures self.nodes.view() == old(self).nodes.view().push(node)
        ensures self.norm_atoms.view() == old(self).norm_atoms.view().push(atoms)
        ensures self.nodes.view().index_at(self.nodes.view().len() - 1usize) == node
    {
        let id = u32::truncate(self.nodes.len());
        self.nodes.push(node);
        self.has_param.push(hp);
        self.norm_atoms.push(atoms);
        if let Option::Some(k) = intern_key(node) { self.intern.insert(k, id); }
        id
    }

    pub fn mk_zero(&mut self) -> (r: u32)
        ensures r == LVL_ZERO
    {
        LVL_ZERO
    }

    /// A node added here is the last one, and it is the one asked for.
    pub fn mk_param(&mut self, name_id: u32) -> u32 with Alloc
        ensures self.nodes.len() > old(self).nodes.len()
            ==> match self.nodes.view().index_at(self.nodes.view().len() - 1usize) {
                LevelNode::Param(x) => x == name_id,
                _ => false,
            }
    {
        let node = LevelNode::Param(name_id);
        if let Option::Some(id) = self.lookup_intern(node) { return id; }
        let id = u32::truncate(self.nodes.len());
        let atoms = single_atom(id, 0u32);
        self.push_node(node, true, atoms)
    }

    /// A node added here is the last one, and it is the one asked for.
    pub fn mk_succ(&mut self, inner: u32) -> u32 with Alloc
        ensures self.nodes.len() > old(self).nodes.len()
            ==> match self.nodes.view().index_at(self.nodes.view().len() - 1usize) {
                LevelNode::Succ(x) => x == inner,
                _ => false,
            }
    {
        let node = LevelNode::Succ(inner);
        if let Option::Some(id) = self.lookup_intern(node) { return id; }
        let idx = inner as usize;
        let hp = self.has_param_at(inner);
        let mut atoms: Vec<(u32, u32)> = Vec::new();
        if idx < self.norm_atoms.len() {
            let n = self.norm_atoms[idx].len();
            atoms.reserve(n);
            for i in 0usize..n {
                let (b, k) = self.norm_atoms[idx][i];
                atoms.push((b, k + 1u32));
            }
        } else {
            atoms.push((LVL_ZERO, 1u32));
        }
        self.push_node(node, hp, atoms)
    }

    /// Atoms of a `Max` node over older nodes. Under every assignment they evaluate to the `nat_max`
    /// of the children's atoms: the `Max` step of the arena's semantic invariant (`level_arena_wf`).
    /// Takes the node so that the atoms cannot be those of another one.
    fn max_atoms(&self, node: LevelNode) -> (r: Vec<(u32, u32)>) with Alloc
        ensures forall x: u32, y: u32 {
            node == LevelNode::Max(x, y)
                && (x as Nat) < self.norm_atoms.view().len()
                && (y as Nat) < self.norm_atoms.view().len()
                ==> forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                    crate::proofs::level_sound::eval_atoms(r.view(), nodes, ls)
                        == nat_max(
                            crate::proofs::level_sound::eval_atoms(self.norm_atoms.view().index_at(x as Nat).view(), nodes, ls),
                            crate::proofs::level_sound::eval_atoms(self.norm_atoms.view().index_at(y as Nat).view(), nodes, ls),
                        )
                }
        }
    {
        if let LevelNode::Max(a, b) = node {
            let ia = a as usize;
            let ib = b as usize;
            if ia < self.norm_atoms.len() && ib < self.norm_atoms.len() {
                return merge_atoms(self.norm_atoms[ia].as_slice(), self.norm_atoms[ib].as_slice());
            }
        }
        single_atom(LVL_ZERO, 0u32)
    }

    /// A node added here is the last one, and it is the one asked for.
    pub fn mk_max(&mut self, a: u32, b: u32) -> u32 with Alloc
        ensures self.nodes.len() > old(self).nodes.len()
            ==> match self.nodes.view().index_at(self.nodes.view().len() - 1usize) {
                LevelNode::Max(x, y) => x == a && y == b,
                _ => false,
            }
    {
        let node = LevelNode::Max(a, b);
        if let Option::Some(id) = self.lookup_intern(node) { return id; }
        let hp = self.has_param_at(a) || self.has_param_at(b);
        let atoms = self.max_atoms(node);
        self.push_node(node, hp, atoms)
    }

    /// Interns an irreducible `IMax(a, p)` where `nodes[p]` is guaranteed `LevelNode::Param(_)`.
    /// A node added here is the last one, and it is the one asked for.
    fn mk_imax_param_rhs(&mut self, a: u32, p: u32) -> u32 with Alloc
        ensures self.nodes.len() > old(self).nodes.len()
            ==> match self.nodes.view().index_at(self.nodes.view().len() - 1usize) {
                LevelNode::IMax(x, y) => x == a && y == p,
                _ => false,
            }
    {
        let node = LevelNode::IMax(a, p);
        if let Option::Some(id) = self.lookup_intern(node) { return id; }
        let ia = a as usize;
        let ip = p as usize;
        let hp = self.has_param_at(a) || self.has_param_at(p);
        if self.is_zero(a) || atoms_eq(self.norm_atoms[ia].as_slice(), self.norm_atoms[ip].as_slice()) {
            let atoms = copy_atoms(&self.norm_atoms[ip]);
            return self.push_node(node, hp, atoms);
        }
        let id = u32::truncate(self.nodes.len());
        let atoms = single_atom(id, 0u32);
        self.push_node(node, hp, atoms)
    }

    /// A node added here is the last one, and it is the one asked for.
    pub fn mk_imax(&mut self, a: u32, b: u32) -> u32 with Alloc
        ensures self.nodes.len() > old(self).nodes.len()
            ==> match self.nodes.view().index_at(self.nodes.view().len() - 1usize) {
                LevelNode::IMax(x, y) => x == a && y == b,
                _ => false,
            }
    {
        let node = LevelNode::IMax(a, b);
        if let Option::Some(id) = self.lookup_intern(node) { return id; }
        let ia = a as usize;
        let ib = b as usize;
        let hp = self.has_param_at(a) || self.has_param_at(b);
        if self.is_zero(b) {
            let z = single_atom(LVL_ZERO, 0u32);
            return self.push_node(node, hp, z);
        }
        if self.is_nonzero(b) {
            let atoms = merge_atoms(self.norm_atoms[ia].as_slice(), self.norm_atoms[ib].as_slice());
            return self.push_node(node, hp, atoms);
        }
        if self.is_zero(a) || atoms_eq(self.norm_atoms[ia].as_slice(), self.norm_atoms[ib].as_slice()) {
            let atoms = copy_atoms(&self.norm_atoms[ib]);
            return self.push_node(node, hp, atoms);
        }
        if let LevelNode::Param(_) = self.node(b) {
            let id = u32::truncate(self.nodes.len());
            let atoms = single_atom(id, 0u32);
            return self.push_node(node, hp, atoms);
        }
        let b_atoms = copy_atoms(&self.norm_atoms[ib]);
        let mut acc: Vec<(u32, u32)> = Vec::new();
        for i in 0usize..b_atoms.len() {
            let bi = b_atoms[i].0;
            match self.node(bi) {
                LevelNode::Param(_) => {
                    let t = self.mk_imax_param_rhs(a, bi);
                    acc = if acc.len() == 0usize { copy_atoms(&self.norm_atoms[t as usize]) }
                        else { merge_atoms(acc.as_slice(), self.norm_atoms[t as usize].as_slice()) };
                }
                LevelNode::IMax(_, y) => {
                    // `imax(a, imax(x, y)) == max(imax(a, y), imax(x, y))` with `y = Param(_)`.
                    let t = self.mk_imax_param_rhs(a, y);
                    let single = single_atom(bi, 0u32);
                    let comb = merge_atoms(self.norm_atoms[t as usize].as_slice(), single.as_slice());
                    acc = if acc.len() == 0usize { comb }
                        else { merge_atoms(acc.as_slice(), comb.as_slice()) };
                }
                _ => {}
            }
        }
        if acc.len() == 0usize { acc.push((LVL_ZERO, 0u32)); }
        self.push_node(node, hp, acc)
    }

    pub fn is_zero(&self, id: u32) -> (r: bool)
        ensures r <==> crate::proofs::level_sound::arena_is_zero_spec(*self, id)
    {
        let idx = id as usize;
        if idx >= self.norm_atoms.len() {
            assert(crate::proofs::level_sound::arena_is_zero_spec(*self, id)) by crush([crate::proofs::level_sound::arena_is_zero_spec]);
            return true;
        }
        let atoms = &self.norm_atoms[idx];
        if atoms.len() == 1usize && atoms[0usize].0 == LVL_ZERO && atoms[0usize].1 == 0u32 {
            assert(crate::proofs::level_sound::arena_is_zero_spec(*self, id)) by crush([crate::proofs::level_sound::arena_is_zero_spec]);
            true
        } else {
            assert(!(if (id as Nat) >= self.norm_atoms.view().len() {
                true
            } else {
                self.norm_atoms.view().index_at(id as Nat).view().len() == 1
                    && self.norm_atoms.view().index_at(id as Nat).view().index_at(0).0 == LVL_ZERO
                    && self.norm_atoms.view().index_at(id as Nat).view().index_at(0).1 == 0u32
            }));
            assert(!crate::proofs::level_sound::arena_is_zero_spec(*self, id));
            false
        }
    }

    pub fn is_nonzero(&self, id: u32) -> (r: bool)
        ensures r <==> crate::proofs::level_sound::arena_is_nonzero_spec(*self, id)
    {
        let idx = id as usize;
        if idx >= self.norm_atoms.len() {
            assert(!((id as Nat) < self.norm_atoms.view().len()
                && exists k: Nat {
                    k < self.norm_atoms.view().index_at(id as Nat).view().len()
                        && self.norm_atoms.view().index_at(id as Nat).view().index_at(k).1 > 0u32
                }));
            assert(!crate::proofs::level_sound::arena_is_nonzero_spec(*self, id));
            return false;
        }
        let atoms = &self.norm_atoms[idx];
        for i in 0usize..atoms.len()
            invariant (i as Nat) <= atoms.view().len()
            invariant forall k: Nat { k < (i as Nat) ==> atoms.view().index_at(k).1 == 0u32 }
        {
            if atoms[i].1 > 0u32 {
                assert((id as Nat) < self.norm_atoms.view().len()
                    && exists k: Nat {
                        k < self.norm_atoms.view().index_at(id as Nat).view().len()
                            && self.norm_atoms.view().index_at(id as Nat).view().index_at(k).1 > 0u32
                    });
                assert(crate::proofs::level_sound::arena_is_nonzero_spec(*self, id));
                return true;
            }
        }
        assert(forall k: Nat { k < atoms.view().len() ==> atoms.view().index_at(k).1 == 0u32 });
        assert(!((id as Nat) < self.norm_atoms.view().len()
            && exists k: Nat {
                k < self.norm_atoms.view().index_at(id as Nat).view().len()
                    && self.norm_atoms.view().index_at(id as Nat).view().index_at(k).1 > 0u32
            }));
        assert(!crate::proofs::level_sound::arena_is_nonzero_spec(*self, id));
        false
    }

    pub fn has_param_at(&self, id: u32) -> bool {
        let idx = id as usize;
        idx < self.has_param.len() && self.has_param[idx]
    }

    pub fn node(&self, id: u32) -> (r: LevelNode)
        ensures ((id as Nat) < self.nodes.view().len() ==> r == self.nodes.view().index_at(id as Nat))
            && (!((id as Nat) < self.nodes.view().len()) ==> r == LevelNode::Zero)
    {
        let idx = id as usize;
        if idx < self.nodes.len() { self.nodes[idx] } else { LevelNode::Zero }
    }

    /// Stack-safe iterative universe parameter substitution with DAG memoization.
    pub fn subst(&mut self, id: u32, param_nids: &[u32], vals: &[u32]) -> u32 with Alloc {
        if param_nids.len() == 0usize || !self.has_param_at(id) { return id; }
        let mut stack: Vec<(u32, bool)> = Vec::with_capacity(16usize);
        let mut memo: HashMap<u32, u32> = HashMap::new();
        stack.push((id, false));
        let mut fuel: usize = (self.nodes.len() + 1usize) * 4usize;
        while stack.len() > 0usize && fuel > 0usize decreases fuel {
            fuel -= 1usize;
            let (cur, visited) = match stack.pop() { Option::Some(p) => p, Option::None => break };
            if memo.contains_key(&cur) { continue; }
            if !self.has_param_at(cur) { memo.insert(cur, cur); continue; }
            match self.node(cur) {
                LevelNode::Zero => { memo.insert(cur, LVL_ZERO); }
                LevelNode::Param(nid) => {
                    let mut res = cur;
                    if let Option::Some(pi) = find_param_idx(param_nids, nid) {
                        if (pi as usize) < vals.len() { res = vals[pi as usize]; }
                    }
                    memo.insert(cur, res);
                }
                LevelNode::Succ(a) => {
                    if !visited { stack.push((cur, true)); stack.push((a, false)); }
                    else {
                        let na = match memo.get(&a) { Option::Some(v) => *v, Option::None => a };
                        let res = if na == a { cur } else { self.mk_succ(na) };
                        memo.insert(cur, res);
                    }
                }
                LevelNode::Max(a, b) => {
                    if !visited { stack.push((cur, true)); stack.push((b, false)); stack.push((a, false)); }
                    else {
                        let na = match memo.get(&a) { Option::Some(v) => *v, Option::None => a };
                        let nb = match memo.get(&b) { Option::Some(v) => *v, Option::None => b };
                        let res = if na == a && nb == b { cur } else { self.mk_max(na, nb) };
                        memo.insert(cur, res);
                    }
                }
                LevelNode::IMax(a, b) => {
                    if !visited { stack.push((cur, true)); stack.push((b, false)); stack.push((a, false)); }
                    else {
                        let na = match memo.get(&a) { Option::Some(v) => *v, Option::None => a };
                        let nb = match memo.get(&b) { Option::Some(v) => *v, Option::None => b };
                        let res = if na == a && nb == b { cur } else { self.mk_imax(na, nb) };
                        memo.insert(cur, res);
                    }
                }
            }
        }
        match memo.get(&id) { Option::Some(v) => *v, Option::None => id }
    }

    fn find_imax_split_param(&self, id: u32) -> Option<u32> {
        let idx = id as usize;
        if idx >= self.norm_atoms.len() { return Option::None; }
        let atoms = &self.norm_atoms[idx];
        for i in 0usize..atoms.len() {
            if let LevelNode::IMax(_, rhs) = self.node(atoms[i].0) {
                if let LevelNode::Param(nid) = self.node(rhs) { return Option::Some(nid); }
            }
        }
        Option::None
    }

    fn subst_norm_single(&mut self, id: u32, p_nid: u32, val: u32) -> u32 with Alloc {
        if !self.has_param_at(id) { return id; }
        let atoms = copy_atoms(&self.norm_atoms[id as usize]);
        let p_arr: [u32; 1usize] = [p_nid];
        let v_arr: [u32; 1usize] = [val];
        let mut acc = LVL_ZERO;
        for i in 0usize..atoms.len() {
            let (base, k) = atoms[i];
            let base_sub = if base == LVL_ZERO { LVL_ZERO } else {
                match self.node(base) {
                    LevelNode::Param(nid) => if nid == p_nid { val } else { base },
                    LevelNode::IMax(x, y) => {
                        let xs = self.subst(x, &p_arr, &v_arr);
                        let ys = match self.node(y) {
                            LevelNode::Param(yn) => if yn == p_nid { val } else { y },
                            _ => self.subst(y, &p_arr, &v_arr),
                        };
                        self.mk_imax(xs, ys)
                    }
                    _ => self.subst(base, &p_arr, &v_arr),
                }
            };
            let mut term = base_sub;
            for _ in 0u32..k { term = self.mk_succ(term); }
            acc = if i == 0usize { term } else { self.mk_max(acc, term) };
        }
        acc
    }

    pub fn is_leq_fast(&self, a: u32, b: u32) -> (r: bool)
        ensures r ==> crate::proofs::level_sound::arena_is_leq_spec(*self, a, b)
    {
        if a == b {
            assert(crate::proofs::level_sound::arena_is_leq_spec(*self, a, b)) by crush([crate::proofs::level_sound::arena_is_leq_spec]);
            return true;
        }
        let za = self.is_zero(a);
        if za {
            assert(crate::proofs::level_sound::arena_is_zero_spec(*self, a));
            assert(crate::proofs::level_sound::arena_is_leq_spec(*self, a, b)) by crush([crate::proofs::level_sound::arena_is_leq_spec]);
            return true;
        }
        if self.is_zero(b) { return false; }
        let ia = a as usize;
        let ib = b as usize;
        if ia >= self.norm_atoms.len() || ib >= self.norm_atoms.len() { return false; }
        let ok = atoms_leq_fast(self.norm_atoms[ia].as_slice(), self.norm_atoms[ib].as_slice());
        if ok {
            assert(crate::proofs::level_sound::atoms_leq_fast_spec(
                self.norm_atoms.view().index_at(a as Nat).view(),
                self.norm_atoms.view().index_at(b as Nat).view(),
            ));
            assert(crate::proofs::level_sound::arena_is_leq_spec(*self, a, b)) by crush([crate::proofs::level_sound::arena_is_leq_spec]);
            true
        } else {
            false
        }
    }

    pub fn is_eq_fast(&self, a: u32, b: u32) -> (r: bool)
        ensures r ==> crate::proofs::level_sound::arena_is_eq_spec(*self, a, b)
    {
        if a == b {
            assert(crate::proofs::level_sound::arena_is_eq_spec(*self, a, b)) by crush([crate::proofs::level_sound::arena_is_eq_spec]);
            return true;
        }
        let ia = a as usize;
        let ib = b as usize;
        if ia < self.norm_atoms.len() && ib < self.norm_atoms.len() {
            let eq = atoms_eq(self.norm_atoms[ia].as_slice(), self.norm_atoms[ib].as_slice());
            if eq {
                assert(crate::proofs::level_sound::atoms_eq_spec(
                    self.norm_atoms.view().index_at(a as Nat).view(),
                    self.norm_atoms.view().index_at(b as Nat).view(),
                ));
                assert(crate::proofs::level_sound::arena_is_eq_spec(*self, a, b)) by crush([crate::proofs::level_sound::arena_is_eq_spec]);
                return true;
            }
        }
        let le_ab = self.is_leq_fast(a, b);
        if le_ab {
            let le_ba = self.is_leq_fast(b, a);
            if le_ba {
                assert(crate::proofs::level_sound::arena_is_leq_spec(*self, a, b) && crate::proofs::level_sound::arena_is_leq_spec(*self, b, a));
                assert(crate::proofs::level_sound::arena_is_eq_spec(*self, a, b)) by crush([crate::proofs::level_sound::arena_is_eq_spec]);
                return true;
            }
        }
        false
    }

    /// What `is_leq_core` decides before it interns anything: the answer, or (`split`) the parameter
    /// to case split on. A `true` answered here is certified by the atom comparison
    /// (`exec_level_leq_sound`).
    fn leq_step(&self, a: u32, b: u32) -> (split: bool, yes: bool, nid: u32)
        ensures !split && yes ==> crate::proofs::level_sound::arena_is_leq_spec(*self, a, b)
    {
        if self.is_leq_fast(a, b) { return (false, true, 0u32); }
        if self.is_zero(b) { return (false, false, 0u32); }
        let ia = a as usize;
        let ib = b as usize;
        if ia >= self.norm_atoms.len() || ib >= self.norm_atoms.len() { return (false, false, 0u32); }
        match self.find_imax_split_param(a) {
            Option::Some(p) => (true, false, p),
            Option::None => match self.find_imax_split_param(b) {
                Option::Some(p) => (true, false, p),
                Option::None => (false, false, 0u32),
            },
        }
    }

    pub(crate) fn is_leq_core(&mut self, a: u32, b: u32, depth: u32) -> bool with Alloc + div {
        let (split, yes, p_nid) = self.leq_step(a, b);
        if !split { return yes; }
        if depth >= MAX_LEQ_SPLIT_DEPTH { return false; }
        let a0 = self.subst_norm_single(a, p_nid, LVL_ZERO);
        let b0 = self.subst_norm_single(b, p_nid, LVL_ZERO);
        if !self.is_leq_core(a0, b0, depth + 1u32) { return false; }
        let p_id = self.mk_param(p_nid);
        let p_succ = self.mk_succ(p_id);
        let a1 = self.subst_norm_single(a, p_nid, p_succ);
        let b1 = self.subst_norm_single(b, p_nid, p_succ);
        self.is_leq_core(a1, b1, depth + 1u32)
    }

    pub fn is_leq(&mut self, a: u32, b: u32) -> bool with Alloc + div { self.is_leq_core(a, b, 0u32) }

    pub fn is_eq(&mut self, a: u32, b: u32) -> bool with Alloc + div {
        if self.is_eq_fast(a, b) { return true; }
        self.is_leq(a, b) && self.is_leq(b, a)
    }

    /// Encodes exact raw `LevelNode` structure in pre-order matching `Replay.lean`'s `encodeLevel`
    /// byte-for-byte for `encodeConstantInfo` hashing (stack-safe iterative).
    pub fn hash_level_structural(&self, id: u32, param_nids: &[u32], out: &mut Vec<u8>) with Alloc {
        let mut stack: Vec<u32> = Vec::with_capacity(16usize);
        stack.push(id);
        let mut fuel: usize = MAX_HASH_STEPS;
        while stack.len() > 0usize && fuel > 0usize decreases fuel {
            fuel -= 1usize;
            let cur = match stack.pop() { Option::Some(v) => v, Option::None => break };
            match self.node(cur) {
                LevelNode::Zero => out.push(0x00u8),
                LevelNode::Succ(l) => { out.push(0x01u8); stack.push(l); }
                LevelNode::Max(l1, l2) => { out.push(0x02u8); stack.push(l2); stack.push(l1); }
                LevelNode::IMax(l1, l2) => { out.push(0x03u8); stack.push(l2); stack.push(l1); }
                LevelNode::Param(nid) => match find_param_idx(param_nids, nid) {
                    Option::Some(idx) => { out.push(0x04u8); push_u32_le(out, idx); }
                    Option::None => { out.push(0x05u8); push_u32_le(out, nid); }
                },
            }
        }
    }
}
