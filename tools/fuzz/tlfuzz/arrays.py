"""Array-and-loop programs for the execution oracle: arrays are values, so a back end that updates
one in place, or lets two share storage across a jump, must never let a later read see it.

Every program keeps several arrays, structs holding arrays, a nested array and an enum holding one
live around loops, and swaps, rotates, copies, writes and reads them in random order, across
branches, `break`, `continue`, `return` and calls. It also holds slices of temporary arrays in
enums, in variants smaller than others, so a back end that looks only at the largest one reuses the
array's storage too early. Indexes are reduced by the length and the arithmetic wraps, so no program
traps.
"""
from __future__ import annotations

import random
from dataclasses import dataclass

from . import lang as L

U64, USIZE = L.U64, L.USIZE


@dataclass(frozen=True)
class RefSlice(L.SliceTy):
    """The type of a local that borrows a slice."""

    def __str__(self) -> str:
        return f"&[{self.elem}]"


@dataclass(frozen=True)
class Named(L.Ty):
    """A type written as given: an instance of a generic enum."""
    name: str

    def __str__(self) -> str:
        return self.name


def lit(v: int, ty=U64) -> L.Lit:
    return L.Lit(ty, v)


def bin(op: str, a: L.Expr, b: L.Expr, ty=None) -> L.Binop:
    return L.Binop(ty or a.ty, op, a, b)


def wadd(a: L.Expr, b: L.Expr) -> L.Expr:
    return L.Method(a.ty, "wrapping_add", a, [b])


def wmul(a: L.Expr, b: L.Expr) -> L.Expr:
    return L.Method(a.ty, "wrapping_mul", a, [b])


def to_u64(e: L.Expr) -> L.Expr:
    return e if e.ty == U64 else L.Conv(U64, "as", e)


class Gen:
    def __init__(self, seed: int):
        r = self.rng = random.Random(seed)
        self.uid = 0
        self.elem = r.choice([L.U8, L.U16, L.U32, U64, U64, L.BOOL])
        # Block arguments of up to nine words go in registers, larger ones through memory.
        self.n = r.choice([1, 2, 3, 4, 5, 8, 9, 10, 13, 17, 33, 70])
        self.arr = L.ArrayTy(self.elem, self.n)
        self.rows = r.choice([2, 3, 4])
        self.cols = r.choice([1, 2, 5, 11])
        self.row = L.ArrayTy(self.elem, self.cols)
        self.grid = L.ArrayTy(self.row, self.rows)
        self.st = L.StructTy("S", (("a", self.arr), ("k", U64), ("b", self.arr)))
        # The front end cannot copy an enum with an array field of its own by value, so it holds `S`.
        self.en = L.EnumTy("E", (L.Variant("A", "tuple", ((None, self.st),)),
                                 L.Variant("B", "tuple", ((None, U64),))))
        self.narrs = r.choice([2, 3, 3, 4])
        self.nstructs = r.choice([1, 2])
        # Enums holding a `W`, a slice and a word, in a variant smaller than their `Huge` one.
        self.huge = L.StructTy("Huge", tuple((f, U64) for f in "abcdef"))
        self.w = L.StructTy("W", (("s", RefSlice(self.elem)), ("k", U64)))
        variant = lambda n, t: L.Variant(n, "tuple", ((None, t),))
        big = lambda n: variant(n, self.huge)
        self.h_en = L.EnumTy("H", (big("Big"), variant("Small", self.w)))
        self.d_en = L.EnumTy("D", (big("Flat"), variant("In", self.h_en)))
        self.p_en = L.EnumTy("P", (big("Large"), variant("Two", L.TupleTy((U64, self.w)))))
        self.g_en = L.EnumTy("G", (big("Wide"), variant("Held", self.w)))
        self.opt = L.EnumTy("Option", (variant("Some", self.h_en), L.Variant("None", "unit", ())))
        self.keep = L.StructTy("Keep", (("h", self.h_en), ("k", U64)))

    def fresh(self, prefix: str) -> str:
        self.uid += 1
        return f"{prefix}{self.uid}"

    def p(self, x: float) -> bool:
        return self.rng.random() < x

    # ---- reads -------------------------------------------------------------------------------

    def arr_name(self) -> str:
        return f"a{self.rng.randrange(self.narrs)}"

    def st_name(self) -> str:
        return f"s{self.rng.randrange(self.nstructs)}"

    def av(self, name: str | None = None) -> L.Var:
        return L.Var(self.arr, name or self.arr_name())

    def sv(self, name: str | None = None) -> L.Var:
        return L.Var(self.st, name or self.st_name())

    def gv(self) -> L.Var:
        return L.Var(self.grid, "g")

    def h(self) -> L.Var:
        return L.Var(U64, "h")

    def scalar(self) -> L.Expr:
        r = self.rng.random()
        if r < 0.3:
            return self.h()
        if r < 0.55:
            return L.Var(U64, "i")
        if r < 0.7:
            return L.Var(U64, "p0")
        return lit(self.rng.randrange(1000))

    def index(self, n: int) -> L.Expr:
        if self.p(0.4):
            return lit(self.rng.randrange(n), USIZE)
        # No method call: the x86_64 back end refuses one in the index of an assigned place.
        e = bin("+", bin("%", self.scalar(), lit(1000)), lit(self.rng.randrange(8)))
        return L.Conv(USIZE, "as", bin("%", e, lit(n)))

    def element(self) -> L.Expr:
        """A read of one element of some array."""
        k = self.rng.choice(["a", "a", "a", "s", "g"])
        if k == "a":
            return L.Index(self.elem, self.av(), self.index(self.n))
        if k == "s":
            f = L.Field(self.arr, self.sv(), self.rng.choice("ab"))
            return L.Index(self.elem, f, self.index(self.n))
        return L.Index(self.elem, L.Index(self.row, self.gv(), self.index(self.rows)), self.index(self.cols))

    def value(self) -> L.Expr:
        """A value of the element type."""
        if self.p(0.45):
            return self.element()
        e = wadd(wmul(self.scalar(), lit(self.rng.choice([1, 3, 31]))), lit(self.rng.randrange(300)))
        if isinstance(self.elem, L.BoolTy):
            return bin("==", bin("%", e, lit(2)), lit(0), L.BOOL)
        return e if self.elem == U64 else L.Conv(self.elem, "truncate", e)

    def cond(self) -> L.Expr:
        e = wadd(self.scalar(), to_u64(self.element()))
        return bin("==", bin("%", e, lit(self.rng.choice([2, 3, 5]))), lit(0), L.BOOL)

    def arr_value(self) -> L.Expr:
        """An array from somewhere: a variable, a field, a call or a literal."""
        k = self.rng.choice(["var", "var", "var", "field", "rev", "mix", "rep"])
        if k == "var":
            return self.av()
        if k == "field":
            return L.Field(self.arr, self.sv(), self.rng.choice("ab"))
        if k == "rev":
            return L.Call(self.arr, "rev", [self.av()])
        if k == "mix":
            x = self.av()
            y = x if self.p(0.4) else self.av()
            return L.Call(self.arr, "mix", [x, y])
        return L.ArrayRep(self.arr, self.value(), self.n)

    def mix_h(self, e: L.Expr) -> L.Assign:
        return L.Assign(self.h(), wadd(wmul(self.h(), lit(31)), to_u64(e)))

    # ---- statements --------------------------------------------------------------------------

    def stmt(self, depth: int, loop: bool) -> list:
        kinds = {"upd": 5, "upd_field": 3, "upd_grid": 2, "swap": 2, "rotate": 1, "copy": 2,
                 "old": 2.5, "field": 2, "struct": 1, "row": 1.5, "sum": 1.5, "dot": 1,
                 "bump": 1.5, "edit": 1, "slice": 1.5, "view": 1.5, "held": 2, "enum": 1.5, "h": 1}
        if depth > 0:
            kinds.update({"if": 2.5, "loop": 1.2, "break": 0.6 if loop else 0,
                          "continue": 0.4 if loop else 0, "return": 0.15})
        k = self.rng.choices(list(kinds), weights=list(kinds.values()))[0]
        if k == "upd":
            return [L.Assign(L.Index(self.elem, self.av(), self.index(self.n)), self.value())]
        if k == "upd_field":
            f = L.Field(self.arr, self.sv(), self.rng.choice("ab"))
            return [L.Assign(L.Index(self.elem, f, self.index(self.n)), self.value())]
        if k == "upd_grid":
            row = L.Index(self.row, self.gv(), self.index(self.rows))
            return [L.Assign(L.Index(self.elem, row, self.index(self.cols)), self.value())]
        if k == "swap":
            t = self.fresh("t")
            x, y = self.arr_name(), self.arr_name()
            return [L.Let(t, self.arr, self.av(x)), L.Assign(self.av(x), self.av(y)),
                    L.Assign(self.av(y), L.Var(self.arr, t))]
        if k == "rotate":
            t = self.fresh("t")
            names = [f"a{j}" for j in range(self.narrs)]
            self.rng.shuffle(names)
            out = [L.Let(t, self.arr, self.av(names[0]))]
            out += [L.Assign(self.av(a), self.av(b)) for a, b in zip(names, names[1:])]
            return out + [L.Assign(self.av(names[-1]), L.Var(self.arr, t))]
        if k == "copy":
            return [L.Assign(self.av(), self.arr_value())]
        if k == "old":
            # The old value stays readable after its source is written.
            t = self.fresh("t")
            x = self.arr_name()
            j = self.index(self.n)
            out = [L.Let(t, self.arr, self.av(x), self.p(0.3)),
                   L.Assign(L.Index(self.elem, self.av(x), j), self.value())]
            out += self.stmt(depth - 1, loop) if self.p(0.4) else []
            out.append(self.mix_h(L.Index(self.elem, L.Var(self.arr, t), j)))
            out.append(self.mix_h(L.Index(self.elem, self.av(x), j)))
            if self.p(0.3):
                out.append(L.Assign(self.av(), L.Var(self.arr, t)))
            return out
        if k == "field":
            f = L.Field(self.arr, self.sv(), self.rng.choice("ab"))
            if self.p(0.5):
                return [L.Assign(f, self.arr_value())]
            return [L.Assign(self.av(), f)]
        if k == "struct":
            s, u = self.st_name(), self.st_name()
            r = self.rng.random()
            if r < 0.4:
                t = self.fresh("t")
                return [L.Let(t, self.st, self.sv(s)), L.Assign(self.sv(s), self.sv(u)),
                        L.Assign(self.sv(u), L.Var(self.st, t))]
            if r < 0.7:
                return [L.Assign(self.sv(s), self.sv(u))]
            x = self.av()
            return [L.Assign(self.sv(s), L.StructLit(self.st, [("a", x), ("k", self.scalar()),
                                                              ("b", x if self.p(0.5) else self.av())]))]
        if k == "row":
            t = self.fresh("t")
            at = self.index(self.rows)
            row = L.Index(self.row, self.gv(), at)
            r = self.rng.random()
            if r < 0.3:
                return [L.Assign(row, L.Index(self.row, self.gv(), self.index(self.rows)))]
            j = self.index(self.cols)
            out = [L.Let(t, self.row, row),
                   L.Assign(L.Index(self.elem, row, j), self.value()),
                   self.mix_h(L.Index(self.elem, L.Var(self.row, t), j))]
            if r < 0.6:
                out.append(L.Assign(L.Index(self.row, self.gv(), self.index(self.rows)), L.Var(self.row, t)))
            return out
        if k == "sum":
            x = self.arr_value()
            return [L.Assign(self.h(), wadd(self.h(), L.Call(U64, "sum", [x])))]
        if k == "dot":
            x = self.av()
            y = x if self.p(0.5) else self.av()
            return [L.Assign(self.h(), wadd(self.h(), L.Call(U64, "dot", [x, y])))]
        if k in ("bump", "edit"):
            # The callee writes through `&mut`: a whole array, or the slice made from one. The value
            # is bound first, since it may read the borrowed array.
            x = self.av()
            t = self.fresh("t")
            out = [L.Let(t, self.elem, self.value())]
            v = L.Var(self.elem, t)
            if k == "bump":
                args = [L.Borrow(L.SliceTy(self.elem), True, x), self.index(self.n), v]
            else:
                args = [L.Borrow(self.arr, True, x), v]
            return out + [L.ExprStmt(L.Call(L.UNIT, k, args))]
        if k == "slice":
            # A live slice into an array, read before and after writes to other arrays.
            t = self.fresh("t")
            x = self.arr_name()
            others = [f"a{j}" for j in range(self.narrs) if f"a{j}" != x]
            sty = RefSlice(self.elem)
            view = L.Var(sty, t)
            out = [L.Let(t, sty, L.AsSlice(sty, self.av(x)))]
            for _ in range(self.rng.randint(1, 3)):
                y = self.rng.choice(others)
                out.append(self.rng.choice([
                    L.Assign(L.Index(self.elem, self.av(y), self.index(self.n)), self.value()),
                    L.Assign(self.av(y), self.av(x)),
                    L.Assign(self.av(y), L.Call(self.arr, "rev", [self.av(y)])),
                ]))
                out.append(self.mix_h(L.Index(self.elem, view, self.index(self.n))))
            out.append(L.Assign(self.h(), wadd(self.h(), L.Call(U64, "two", [view, view]))))
            return out
        if k == "view":
            # A slice of a temporary array that nothing else reads again: only the pointer keeps
            # its storage alive. It may be picked by a branch, so that it crosses a jump.
            sty = RefSlice(self.elem)
            u, t = self.fresh("t"), self.fresh("t")
            out = [L.Let(u, self.arr, self.arr_value())]
            view = L.AsSlice(sty, L.Var(self.arr, u))
            if self.p(0.5):
                w = self.fresh("t")
                out.append(L.Let(w, self.arr, self.arr_value()))
                view = L.IfExpr(sty, self.cond(), L.Block([], view),
                                L.Block([], L.AsSlice(sty, L.Var(self.arr, w))))
            out.append(L.Let(t, sty, view))
            held = L.Var(sty, t)
            for _ in range(self.rng.randint(1, 3)):
                out += self.stmt(0, loop) if self.p(0.6) else [L.Assign(self.av(), self.arr_value())]
                out.append(self.mix_h(L.Index(self.elem, held, self.index(self.n))))
            out.append(L.Assign(self.h(), wadd(self.h(), L.Call(U64, "two", [held, held]))))
            return out
        if k == "held":
            # As `view`, but the slice is held by an enum, in a variant smaller than another.
            u, t = self.fresh("t"), self.fresh("t")
            out = [L.Let(u, self.arr, self.arr_value())]
            ty, value = self.holder(L.AsSlice(RefSlice(self.elem), L.Var(self.arr, u)))
            out.append(L.Let(t, ty, value))
            for _ in range(self.rng.randint(1, 3)):
                out += self.stmt(0, loop) if self.p(0.6) else [L.Assign(self.av(), self.arr_value())]
                out.append(self.mix_h(self.peek(L.Var(ty, t), self.index(self.n))))
            return out
        if k == "enum":
            e = L.Var(self.en, "e")
            r = self.rng.random()
            if r < 0.25:
                return [L.Assign(e, L.EnumLit(self.en, "A", [self.sv()]))]
            if r < 0.35:
                return [L.Assign(e, L.EnumLit(self.en, "B", [self.h()]))]
            x, v = self.fresh("b"), self.fresh("b")
            y = self.st_name()
            bound = L.Field(self.arr, L.Var(self.st, x), self.rng.choice("ab"))
            a_body = [L.Assign(self.sv(y), L.Var(self.st, x)),
                      L.Assign(L.Index(self.elem, L.Field(self.arr, self.sv(y), self.rng.choice("ab")),
                                       self.index(self.n)), self.value()),
                      self.mix_h(L.Index(self.elem, bound, self.index(self.n)))]
            if self.p(0.6):
                a_body.append(L.Assign(e, L.EnumLit(self.en, "A", [self.sv(y)])))
            b_body = [self.mix_h(L.Var(U64, v)), L.Assign(e, L.EnumLit(self.en, "A", [self.sv()]))]
            arms = [(L.PCtor(self.en, "A", [L.PBind(x, self.st)]), None, L.Block(a_body)),
                    (L.PCtor(self.en, "B", [L.PBind(v, U64)]), None, L.Block(b_body))]
            return [L.ExprStmt(L.Match(L.UNIT, e, arms))]
        if k == "h":
            return [self.mix_h(self.element())]
        if k == "if":
            then = L.Block(self.stmts(self.rng.randint(1, 3), depth - 1, loop))
            els = L.Block(self.stmts(self.rng.randint(1, 3), depth - 1, loop)) if self.p(0.6) else None
            return [L.If(self.cond(), then, els)]
        if k == "loop":
            j = self.fresh("j")
            body = self.stmts(self.rng.randint(1, 4), depth - 1, True)
            return [L.For(j, U64, lit(0), lit(self.rng.randint(0, 4)), [], L.Block(body))]
        if k == "break":
            return [L.If(self.cond(), L.Block(self.stmts(self.rng.randint(0, 1), 0, loop) + [L.Break()]))]
        if k == "continue":
            return [L.If(self.cond(), L.Block([L.Continue()]))]
        if k == "return":
            return [L.If(self.cond(), L.Block([L.Return(self.digest())]))]
        raise ValueError(k)

    def huge_value(self) -> L.Expr:
        return L.StructLit(self.huge, [(f, self.scalar()) for f, _ in self.huge.fields])

    def holder(self, view: L.Expr) -> tuple:
        """A value holding the slice `view` inside enums, and its type."""
        w = L.StructLit(self.w, [("s", view), ("k", self.scalar())])
        small = L.EnumLit(self.h_en, "Small", [w])
        k = self.rng.choice(["h", "branch", "call", "d", "p", "g", "opt", "arr", "keep"])
        if k == "h":
            return self.h_en, small
        if k == "branch":
            big = L.EnumLit(self.h_en, "Big", [self.huge_value()])
            return self.h_en, L.IfExpr(self.h_en, self.cond(), L.Block([], small), L.Block([], big))
        if k == "call":
            return self.h_en, L.Call(self.h_en, "small", [view, self.scalar()])
        if k == "d":
            return self.d_en, L.EnumLit(self.d_en, "In", [small])
        if k == "p":
            pair = L.TupleLit(L.TupleTy((U64, self.w)), [self.scalar(), w])
            return self.p_en, L.EnumLit(self.p_en, "Two", [pair])
        if k == "g":
            return Named("G<W>"), L.EnumLit(self.g_en, "Held", [w])
        if k == "opt":
            return Named("Option<H>"), L.EnumLit(self.opt, "Some", [small])
        if k == "arr":
            ty = L.ArrayTy(self.h_en, 2)
            elems = [small, L.EnumLit(self.h_en, "Big", [self.huge_value()])]
            if self.p(0.5):
                elems.reverse()
            return ty, L.ArrayLit(ty, elems)
        return self.keep, L.StructLit(self.keep, [("h", small), ("k", self.scalar())])

    def peek(self, held: L.Var, index: L.Expr) -> L.Expr:
        """A word read through the slice `held` holds, or from its large variant."""
        ty = held.ty
        if ty == self.keep:
            return L.Call(U64, "peek_h", [L.Field(self.h_en, held, "h"), index])
        if isinstance(ty, L.ArrayTy):
            return L.Call(U64, "peek_h", [L.Index(self.h_en, held, self.index(2)), index])
        name = {"H": "peek_h", "D": "peek_d", "P": "peek_p", "G<W>": "peek_g", "Option<H>": "peek_o"}
        return L.Call(U64, name[str(ty)], [held, index])

    def peekers(self) -> list:
        T, i = self.elem, L.Var(USIZE, "i")
        w, b = L.Var(self.w, "w"), L.Var(self.huge, "b")
        through = lambda e: wadd(to_u64(L.Index(T, L.Field(RefSlice(T), e, "s"), i)), L.Field(U64, e, "k"))
        arm = lambda en, v, pats, e: (L.PCtor(en, v, pats), None, L.Block([], e))
        large = lambda en, v, f: arm(en, v, [L.PBind("b", self.huge)], L.Field(U64, b, f))
        holds_w = lambda en, v: arm(en, v, [L.PBind("w", self.w)], through(w))
        x = lambda ty: L.Var(ty, "x")
        inner = lambda h: L.Call(U64, "peek_h", [L.Var(self.h_en, h), i])
        # A nested pattern is not supported, so the pair is bound and then taken apart.
        pair_ty = L.TupleTy((U64, self.w))
        unpair = L.LetPat(L.PTuple([L.PBind("n", U64), L.PBind("w", self.w)]), L.Var(pair_ty, "t"))
        two = (L.PCtor(self.p_en, "Two", [L.PBind("t", pair_ty)]), None,
               L.Block([unpair], wadd(L.Var(U64, "n"), through(w))))
        arms = {
            "peek_h": (self.h_en, [holds_w(self.h_en, "Small"), large(self.h_en, "Big", "a")]),
            "peek_d": (self.d_en, [arm(self.d_en, "In", [L.PBind("h", self.h_en)], inner("h")),
                                   large(self.d_en, "Flat", "b")]),
            "peek_p": (self.p_en, [two, large(self.p_en, "Large", "c")]),
            "peek_g": (Named("G<W>"), [holds_w(self.g_en, "Held"), large(self.g_en, "Wide", "d")]),
            "peek_o": (Named("Option<H>"), [arm(self.opt, "Some", [L.PBind("h", self.h_en)], inner("h")),
                                            (L.PCtor(self.opt, "None", []), None, L.Block([], lit(7)))]),
        }
        fns = [L.Fn(name, [L.Param("x", ty), L.Param("i", USIZE)], U64, L.Block([], L.Match(U64, x(ty), a)))
               for name, (ty, a) in arms.items()]
        s = L.Var(RefSlice(T), "s")
        lit_w = L.StructLit(self.w, [("s", s), ("k", L.Var(U64, "k"))])
        fns.append(L.Fn("small", [L.Param("s", L.SliceTy(T), "ref"), L.Param("k", U64)], self.h_en,
                        L.Block([], L.EnumLit(self.h_en, "Small", [lit_w]))))
        for f in fns:
            f.effects = ["div"]
        return fns

    def held_decls(self) -> list:
        return ["pub struct Huge { " + ", ".join(f"pub {f}: u64" for f, _ in self.huge.fields) + " }",
                f"pub struct W<'a> {{ pub s: &'a [{self.elem}], pub k: u64 }}",
                "pub enum H<'a> { Big(Huge), Small(W<'a>) }",
                "pub enum D<'a> { Flat(Huge), In(H<'a>) }",
                "pub enum P<'a> { Large(Huge), Two((u64, W<'a>)) }",
                "pub enum G<X> { Wide(Huge), Held(X) }",
                "pub struct Keep<'a> { pub h: H<'a>, pub k: u64 }",
                "impl<X: Copy> Copy for G<X> {}"] + [f"impl Copy for {n} {{}}" for n in
                                                     ("Huge", "W", "H", "D", "P", "Keep")]

    def stmts(self, n: int, depth: int, loop: bool) -> list:
        out = []
        for _ in range(n):
            out += self.stmt(depth, loop)
        return out

    def digest(self) -> L.Expr:
        """Every element of every array variable."""
        terms = [self.h()]
        terms += [L.Call(U64, "sum", [self.av(f"a{j}")]) for j in range(self.narrs)]
        for j in range(self.nstructs):
            s = self.sv(f"s{j}")
            terms += [L.Call(U64, "sum", [L.Field(self.arr, s, f)]) for f in "ab"]
            terms.append(L.Field(U64, s, "k"))
        terms.append(L.Call(U64, "sum_grid", [self.gv()]))
        held = L.Field(self.arr, L.Var(self.st, "w"), "a")
        terms.append(L.Match(U64, L.Var(self.en, "e"), [
            (L.PCtor(self.en, "A", [L.PBind("w", self.st)]), None, L.Block([], L.Call(U64, "sum", [held]))),
            (L.PCtor(self.en, "B", [L.PBind("w", U64)]), None, L.Block([], L.Var(U64, "w")))]))
        acc = terms[0]
        for t in terms[1:]:
            acc = wadd(wmul(acc, lit(1000003)), t)
        return acc

    # ---- functions ---------------------------------------------------------------------------

    def helpers(self) -> list:
        n, T = self.n, self.elem
        x, y, z, s, t = (L.Var(self.arr, "x"), L.Var(self.arr, "y"), L.Var(self.arr, "z"),
                         L.Var(L.SliceTy(T), "s"), L.Var(L.SliceTy(T), "t"))
        acc = L.Var(U64, "acc")
        k = L.Var(USIZE, "k")
        zero, N = lit(0, USIZE), lit(n, USIZE)
        step = lambda e: L.Assign(acc, wadd(wmul(acc, lit(131)), to_u64(e)))
        over = lambda hi, body: L.For("k", USIZE, zero, hi, [], L.Block(body))
        init = L.Let("acc", U64, lit(7), True)
        next_k = bin("%", bin("+", k, lit(1, USIZE)), N)
        back = bin("-", bin("-", N, lit(1, USIZE)), k)
        row = L.Var(self.row, "w")
        fns = [
            L.Fn("sum", [L.Param("x", self.arr)], U64,
                 L.Block([init, over(N, [step(L.Index(T, x, k))])], acc)),
            L.Fn("dot", [L.Param("x", self.arr), L.Param("y", self.arr)], U64,
                 L.Block([init, over(N, [step(L.Index(T, x, k)), step(L.Index(T, y, k))])], acc)),
            L.Fn("two", [L.Param("s", L.SliceTy(T), "ref"), L.Param("t", L.SliceTy(T), "ref")], U64,
                 L.Block([init, over(L.Len(USIZE, s), [step(L.Index(T, s, k)), step(L.Index(T, t, k))])],
                         acc)),
            L.Fn("rev", [L.Param("x", self.arr)], self.arr,
                 L.Block([L.Let("y", self.arr, x, True),
                          over(N, [L.Assign(L.Index(T, y, k), L.Index(T, x, back))])], y)),
            L.Fn("mix", [L.Param("x", self.arr), L.Param("y", self.arr)], self.arr,
                 L.Block([L.Let("z", self.arr, x, True),
                          over(N, [L.Assign(L.Index(T, z, k), L.Index(T, y, next_k)),
                                   L.Assign(L.Index(T, z, next_k), L.Index(T, x, k))])], z)),
            L.Fn("bump", [L.Param("s", L.SliceTy(T), "mut"), L.Param("i", USIZE), L.Param("v", T)],
                 L.UNIT,
                 L.Block([L.Assign(L.Index(T, s, bin("%", L.Var(USIZE, "i"), L.Len(USIZE, s))),
                                   L.Var(T, "v"))])),
            L.Fn("edit", [L.Param("x", self.arr, "mut"), L.Param("v", T)], L.UNIT,
                 L.Block([L.Let("y", self.arr, L.Deref(self.arr, "x"), False),
                          L.Assign(L.Index(T, x, zero), L.Var(T, "v")),
                          L.Assign(L.Index(T, x, lit(n - 1, USIZE)), L.Index(T, y, zero))])),
            L.Fn("sum_grid", [L.Param("g", self.grid)], U64,
                 L.Block([init, over(lit(self.rows, USIZE), [
                     L.Let("w", self.row, L.Index(self.row, L.Var(self.grid, "g"), k)),
                     L.For("c", USIZE, zero, lit(self.cols, USIZE), [],
                           L.Block([step(L.Index(T, row, L.Var(USIZE, "c")))]))])], acc)),
        ]
        for f in fns:
            f.effects = ["div"]
        return fns

    def test_fn(self, k: int) -> L.Fn:
        body = [L.Let("h", U64, lit(self.rng.randrange(100)), True), L.Let("i", U64, lit(0), True)]
        p0 = L.Var(U64, "p0")
        for j in range(self.narrs):
            e = wadd(p0, lit(j))
            if isinstance(self.elem, L.BoolTy):
                e = bin("==", bin("%", e, lit(2)), lit(0), L.BOOL)
            elif self.elem != U64:
                e = L.Conv(self.elem, "truncate", e)
            body.append(L.Let(f"a{j}", self.arr, L.ArrayRep(self.arr, e, self.n), True))
        for j in range(self.nstructs):
            body.append(L.Let(f"s{j}", self.st, L.StructLit(self.st, [
                ("a", self.av()), ("k", lit(j)), ("b", self.av())]), True))
        first = L.ArrayRep(self.row, L.Index(self.elem, self.av(), lit(0, USIZE)), self.cols)
        body.append(L.Let("g", self.grid, L.ArrayRep(self.grid, first, self.rows), True))
        body.append(L.Let("e", self.en, L.EnumLit(self.en, "A", [self.sv()]), True))
        rounds = L.Var(U64, "rounds")
        i = L.Var(U64, "i")
        body.append(L.Let("rounds", U64, wadd(lit(2), bin("%", p0, lit(self.rng.choice([2, 4, 6]))))))
        loop = [L.Assign(i, bin("+", i, lit(1)))] + self.stmts(self.rng.randint(3, 9), 2, True)
        body.append(L.While(bin("<", i, rounds, L.BOOL), [bin("<=", i, i, L.BOOL)],
                            bin("-", rounds, i), L.Block(loop)))
        return L.Fn(f"t{k}", [L.Param("p0", U64)], U64, L.Block(body, self.digest()), effects=["div"])

    def program(self) -> L.Program:
        tests = [self.test_fn(k) for k in range(2)]
        checks = [L.Check(L.Call(U64, f.name, [lit(self.rng.randrange(1000))]))
                  for f in tests for _ in range(2)]
        return L.Program([self.st], [self.en], self.helpers() + self.peekers() + tests, checks,
                         imports=["lang::copy::Copy", "lang::option::Option"],
                         impls=["impl Copy for S {}", "impl Copy for E {}"] + self.held_decls())
