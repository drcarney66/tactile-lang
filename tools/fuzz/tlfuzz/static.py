"""Whether a changed program still has a meaning: names, types, mutability and exhaustiveness.

The generator only builds well-formed programs; a deleted line or a changed operand can break one.
A compiler that accepts such a program has given a meaning to text that has none.
"""
from __future__ import annotations

from . import lang as L


class Bad(Exception):
    pass


CMP = ("==", "!=", "<", "<=", ">", ">=")


class Checker:
    def __init__(self, prog: L.Program):
        self.prog = prog
        self.fns = {f.name: f for f in prog.fns}
        self.structs = {s.name: s for s in prog.structs}
        self.enums = {e.name: e for e in prog.enums}
        self.ret = L.UNIT  # what `return` must give in the function being checked
        self.loops = 0  # how many loops enclose the statement being checked

    def fail(self, why: str):
        raise Bad(why)

    def same(self, a, b, what: str):
        if a != b:
            self.fail(f"{what}: {a} is not {b}")

    def declared(self, t):
        if isinstance(t, L.StructTy):
            if t.name not in self.structs:
                self.fail(f"no struct {t.name}")
            for _, f in t.fields:
                self.declared(f)
        elif isinstance(t, L.EnumTy):
            if t.name not in self.enums:
                self.fail(f"no enum {t.name}")
        elif isinstance(t, L.TupleTy):
            for x in t.elems:
                self.declared(x)
        elif isinstance(t, (L.ArrayTy, L.SliceTy)):
            self.declared(t.elem)

    # sc: name -> (type, mutable, mode)
    def lookup(self, sc, name):
        if name not in sc:
            self.fail(f"undefined name {name}")
        return sc[name]

    def expr(self, e, sc, spec=False):
        t = type(e)
        if t is L.Lit:
            if isinstance(e.ty, L.IntTy) and not e.ty.fits(e.value):
                self.fail(f"literal {e.value} out of {e.ty}")
            return
        if t is L.Var:
            ty, _, _ = self.lookup(sc, e.name)
            self.same(ty, e.ty, f"use of {e.name}")
            return
        if t is L.Deref:
            ty, _, mode = self.lookup(sc, e.name)
            if mode == "val":
                self.fail(f"deref of {e.name}")
            self.same(ty, e.ty, f"deref of {e.name}")
            return
        if t is L.ResultVar:
            self.lookup(sc, e.name)
            return
        if t is L.Old:
            self.expr(e.arg, sc, spec)
            return
        if t is L.Binop:
            self.expr(e.lhs, sc, spec)
            self.expr(e.rhs, sc, spec)
            if e.op in ("<<", ">>"):
                self.same(e.lhs.ty, e.ty, "shift")
                if not spec:
                    self.same(e.rhs.ty, L.U32, "shift amount")
                return
            if e.op in CMP:
                self.same(e.lhs.ty, e.rhs.ty, e.op)
                return
            if e.op in ("&&", "||", "==>"):
                self.same(e.lhs.ty, L.BOOL, e.op)
                self.same(e.rhs.ty, L.BOOL, e.op)
                return
            self.same(e.lhs.ty, e.ty, e.op)
            self.same(e.rhs.ty, e.ty, e.op)
            return
        if t is L.Unop:
            self.expr(e.arg, sc, spec)
            if e.op == "-" and isinstance(e.ty, L.IntTy) and not e.ty.signed:
                self.fail("negation of an unsigned value")
            self.same(e.arg.ty, e.ty, e.op)
            return
        if t is L.Method:
            self.expr(e.recv, sc, spec)
            for a in e.args:
                self.expr(a, sc, spec)
                self.same(a.ty, e.ty, e.method)
            self.same(e.recv.ty, e.ty, e.method)
            return
        if t is L.Conv:
            self.expr(e.arg, sc, spec)
            return
        if t is L.IfExpr:
            self.expr(e.cond, sc, spec)
            self.same(e.cond.ty, L.BOOL, "if")
            for b in (e.then, e.els):
                self.block(b, dict(sc), e.ty, spec)
            return
        if t is L.Call:
            f = self.fns.get(e.fn)
            if f is None:
                self.fail(f"no function {e.fn}")
            if len(f.params) != len(e.args):
                self.fail(f"arity of {e.fn}")
            self.same(f.ret, e.ty, f"result of {e.fn}")
            for p, a in zip(f.params, e.args):
                self.expr(a, sc, spec)
                if isinstance(a, L.Borrow):
                    self.same(a.place.ty, p.ty, f"argument of {e.fn}")
                else:
                    self.same(a.ty, p.ty, f"argument of {e.fn}")
            return
        if t is L.Borrow:
            self.expr(e.place, sc, spec)
            if e.mut:
                self.writable(e.place, sc)
            return
        if t is L.Field:
            self.expr(e.base, sc, spec)
            st = e.base.ty
            if not isinstance(st, L.StructTy) or e.name not in dict(st.fields):
                self.fail(f"no field {e.name}")
            self.same(st.field_ty(e.name), e.ty, f"field {e.name}")
            return
        if t is L.TupleIdx:
            self.expr(e.base, sc, spec)
            return
        if t is L.TupleLit:
            for x, want in zip(e.elems, e.ty.elems):
                self.expr(x, sc, spec)
                self.same(x.ty, want, "tuple element")
            return
        if t is L.StructLit:
            self.declared(e.ty)
            names = [n for n, _ in e.fields]
            if len(set(names)) != len(names):
                self.fail("a field written twice")
            if e.base is None and set(names) != {n for n, _ in e.ty.fields}:
                self.fail("missing field")
            for n, x in e.fields:
                self.expr(x, sc, spec)
                self.same(x.ty, e.ty.field_ty(n), f"field {n}")
            if e.base is not None:
                self.expr(e.base, sc, spec)
                self.same(e.base.ty, e.ty, "update base")
            return
        if t is L.EnumLit:
            self.declared(e.ty)
            v = e.ty.variant(e.variant)
            args = [x for _, x in e.args] if v.kind == "record" else e.args
            for x in args:
                self.expr(x, sc, spec)
            return
        if t is L.Match:
            self.match(e, sc, spec)
            return
        if t is L.Index:
            self.expr(e.base, sc, spec)
            self.expr(e.index, sc, spec)
            if not isinstance(e.base.ty, (L.ArrayTy, L.SliceTy)):
                self.fail("index of a non-array")
            self.same(e.base.ty.elem, e.ty, "element")
            self.same(e.index.ty, L.USIZE, "index")
            return
        if t is L.ArrayLit:
            if len(e.elems) != e.ty.n:
                self.fail("array length")
            for x in e.elems:
                self.expr(x, sc, spec)
                self.same(x.ty, e.ty.elem, "element")
            return
        if t is L.ArrayRep:
            self.expr(e.elem, sc, spec)
            self.same(e.elem.ty, e.ty.elem, "element")
            return
        if t is L.Len:
            self.expr(e.base, sc, spec)
            return
        if t is L.AsSlice:
            self.expr(e.base, sc, spec)
            if not isinstance(e.base.ty, (L.ArrayTy, L.SliceTy)):
                self.fail("slice of a non-array")
            if e.mut:
                self.writable(e.base, sc)
            return
        self.fail(f"unknown expression {t.__name__}")

    def writable(self, place, sc):
        while True:
            if isinstance(place, L.Var):
                _, mutable, mode = self.lookup(sc, place.name)
                if not mutable and mode != "mut":
                    self.fail(f"{place.name} is not mutable")
                return
            if isinstance(place, L.Deref):
                _, _, mode = self.lookup(sc, place.name)
                if mode != "mut":
                    self.fail(f"{place.name} is not a &mut parameter")
                return
            if not isinstance(place, (L.Field, L.TupleIdx, L.Index)):
                self.fail("not a place")
            place = place.base

    def pattern(self, p, ty, sc):
        t = type(p)
        if t is L.PWild:
            return
        if t is L.PBind:
            self.same(p.ty, ty, "binding")
            sc[p.name] = (ty, False, "val")
            return
        if t in (L.PLit, L.PRange):
            self.same(p.ty, ty, "literal pattern")
            return
        if t is L.POr:
            for a in p.alts:
                self.pattern(a, ty, sc)
            return
        if t is L.PTuple:
            if not isinstance(ty, L.TupleTy) or len(ty.elems) != len(p.elems):
                self.fail("tuple pattern")
            for a, x in zip(p.elems, ty.elems):
                self.pattern(a, x, sc)
            return
        if t is L.PStruct:
            self.same(p.ty, ty, "struct pattern")
            for n, a in p.fields:
                self.pattern(a, ty.field_ty(n), sc)
            return
        if t is L.PCtor:
            self.same(p.enum, ty, "variant pattern")
            v = p.enum.variant(p.variant)
            if v.kind == "record":
                ftys = dict(v.fields)
                for n, a in p.args:
                    self.pattern(a, ftys[n], sc)
            else:
                for a, (_, x) in zip(p.args, v.fields):
                    self.pattern(a, x, sc)
            return
        self.fail("unknown pattern")

    def irrefutable(self, p) -> bool:
        t = type(p)
        if t in (L.PWild, L.PBind):
            return True
        if t is L.PTuple:
            return all(self.irrefutable(a) for a in p.elems)
        if t is L.PStruct:
            return all(self.irrefutable(a) for _, a in p.fields)
        if t is L.PCtor:
            if len(p.enum.variants) != 1:
                return False
            v = p.enum.variant(p.variant)
            pats = [a for _, a in p.args] if v.kind == "record" else p.args
            return all(self.irrefutable(a) for a in pats)
        return False

    def exhaustive(self, scrut_ty, arms) -> bool:
        covered: set = set()
        for pat, guard, _ in arms:
            if guard is not None:
                continue
            if self.irrefutable(pat):
                return True
            for q in pat.alts if isinstance(pat, L.POr) else [pat]:
                if isinstance(q, L.PCtor):
                    v = q.enum.variant(q.variant)
                    pats = [a for _, a in q.args] if v.kind == "record" else q.args
                    if all(self.irrefutable(a) for a in pats):
                        covered.add(q.variant)
                elif isinstance(q, L.PLit) and isinstance(scrut_ty, L.BoolTy):
                    covered.add(q.value)
        if isinstance(scrut_ty, L.EnumTy):
            return covered >= {v.name for v in scrut_ty.variants}
        if isinstance(scrut_ty, L.BoolTy):
            return covered >= {True, False}
        return False

    def match(self, e: L.Match, sc, spec):
        self.expr(e.scrut, sc, spec)
        if not e.arms or not self.exhaustive(e.scrut.ty, e.arms):
            self.fail("non-exhaustive match")
        for pat, guard, body in e.arms:
            inner = dict(sc)
            self.pattern(pat, e.scrut.ty, inner)
            if guard is not None:
                self.expr(guard, inner, spec)
                self.same(guard.ty, L.BOOL, "guard")
            self.block(body, inner, e.ty, spec)

    def block(self, b: L.Block, sc, want=L.UNIT, spec=False):
        """`want`: the type of the block's value."""
        for s in b.stmts:
            self.stmt(s, sc)
        if b.tail is not None:
            self.expr(b.tail, sc, spec)
            if want is not L.UNIT:
                self.same(b.tail.ty, want, "block value")
        elif want is not L.UNIT and not (b.stmts and isinstance(b.stmts[-1], L.Return)):
            self.fail("a block without its value")

    def stmt(self, s, sc):
        t = type(s)
        if t is L.Let:
            self.declared(s.ty)
            self.expr(s.value, sc)
            self.same(s.value.ty, s.ty, f"let {s.name}")
            sc[s.name] = (s.ty, s.mutable, "val")
        elif t is L.LetPat:
            self.expr(s.value, sc)
            if not self.irrefutable(s.pat):
                self.fail("refutable let")
            self.pattern(s.pat, s.value.ty, sc)
        elif t is L.Assign:
            self.expr(s.place, sc)
            self.writable(s.place, sc)
            self.expr(s.value, sc)
            self.same(s.value.ty, s.place.ty, "assignment")
        elif t is L.If:
            self.expr(s.cond, sc)
            self.same(s.cond.ty, L.BOOL, "if")
            self.block(s.then, dict(sc))
            if s.els is not None:
                self.block(s.els, dict(sc))
        elif t is L.IfLet:
            self.expr(s.value, sc)
            inner = dict(sc)
            self.pattern(s.pat, s.value.ty, inner)
            self.block(s.then, inner)
            if s.els is not None:
                self.block(s.els, dict(sc))
        elif t is L.While:
            self.expr(s.cond, sc)
            self.same(s.cond.ty, L.BOOL, "while")
            for inv in s.invariants:
                self.expr(inv, sc, True)
            if s.decreases is not None:
                self.expr(s.decreases, sc, True)
            self.loop_body(s.body, dict(sc))
        elif t is L.For:
            self.expr(s.lo, sc)
            self.expr(s.hi, sc)
            self.same(s.lo.ty, s.ty, "range")
            self.same(s.hi.ty, s.ty, "range")
            inner = dict(sc)
            inner[s.var] = (s.ty, False, "val")
            for inv in s.invariants:
                self.expr(inv, inner, True)
            self.loop_body(s.body, inner)
        elif t is L.Loop:
            self.loop_body(s.body, dict(sc))
        elif t in (L.Break, L.Continue):
            if not self.loops:
                self.fail("break outside a loop")
        elif t is L.Return:
            if s.value is None:
                self.same(self.ret, L.UNIT, "return")
            else:
                self.expr(s.value, sc)
                self.same(s.value.ty, self.ret, "return")
        elif t is L.Assert:
            self.expr(s.cond, sc, True)
        elif t is L.ExprStmt:
            self.expr(s.expr, sc)
        elif t is L.Defer:
            self.block(s.body, dict(sc))
        else:
            self.fail(f"unknown statement {t.__name__}")

    def loop_body(self, b, sc):
        self.loops += 1
        try:
            self.block(b, sc)
        finally:
            self.loops -= 1

    def fn(self, f: L.Fn):
        self.ret, self.loops = f.ret, 0
        sc = {}
        for p in f.params:
            self.declared(p.ty)
            sc[p.name] = (p.ty, p.mutable, p.mode)
        self.declared(f.ret)
        for r in f.requires:
            self.expr(r, sc, True)
        post = dict(sc)
        post["r"] = (f.ret, False, "val")
        for q in f.ensures:
            self.expr(q, post, True)
        self.block(f.body, dict(sc), f.ret)

    def program(self):
        for s in self.prog.structs:
            for _, t in s.fields:
                self.declared(t)
        for e in self.prog.enums:
            for v in e.variants:
                for _, t in v.fields:
                    self.declared(t)
        if len(self.fns) != len(self.prog.fns):
            self.fail("two functions with one name")
        for f in self.prog.fns:
            self.fn(f)
        for chk in self.prog.checks:
            self.expr(chk.call, {})


def why_illformed(prog: L.Program) -> str | None:
    """None if the program has a meaning, else why it has none."""
    try:
        Checker(prog).program()
    except Bad as b:
        return str(b)
    except (KeyError, AttributeError, ValueError) as ex:
        return f"ill-formed: {type(ex).__name__} {ex}"
    return None
