"""Reference interpreter: what the machine does, written without reference to the compiler.

Modes:
  checked  the Core0 x86_64 back end: every integer overflow, underflow, division by zero,
           MIN / -1, over-wide shift, negation of MIN, out-of-range narrow and out-of-bounds index
           stops the program (Trap).
  wrap     the C back end's unverified code, as documented in README.md ("emits no run-time stop
           for integer overflow, narrowing, oversized shifts or out-of-range indexing; the C back
           end stops division by zero"): arithmetic wraps, shift amounts are masked, narrow
           truncates, MIN / -1 wraps, division by zero traps, an out-of-bounds index is undefined.

With `check_contracts`, requires/ensures/invariant/decreases/assert clauses are evaluated in the
mathematical integers and a false one raises Violation.
"""
from __future__ import annotations

from . import lang as L


class Trap(Exception):
    pass


class Diverge(Exception):
    pass


class Undefined(Exception):
    """The program has no defined behaviour in this mode (out-of-bounds index in wrap mode)."""


class Violation(Exception):
    def __init__(self, kind: str, where: str, detail: str = ""):
        super().__init__(f"{kind} in {where} {detail}")
        self.kind = kind
        self.where = where
        self.detail = detail


class SpecUndef(Exception):
    """A specification expression without a value (division by zero, negative `as Nat`)."""


class _Break(Exception):
    pass


class _Continue(Exception):
    pass


class _Return(Exception):
    def __init__(self, value):
        self.value = value


class EnumVal:
    __slots__ = ("variant", "args")

    def __init__(self, variant, args):
        self.variant = variant
        self.args = args

    def __eq__(self, other):
        return isinstance(other, EnumVal) and (self.variant, self.args) == (other.variant, other.args)

    def __repr__(self):
        return f"{self.variant}{self.args}"


class SliceVal:
    __slots__ = ("data", "start", "n")

    def __init__(self, data, start, n):
        self.data = data
        self.start = start
        self.n = n


class RefVal:
    __slots__ = ("container", "key")

    def __init__(self, container, key):
        self.container = container
        self.key = key


def copyval(v):
    if isinstance(v, list):
        return [copyval(x) for x in v]
    if isinstance(v, dict):
        return {k: copyval(x) for k, x in v.items()}
    if isinstance(v, EnumVal):
        return EnumVal(v.variant, copyval(v.args))
    return v


def deref(v):
    while isinstance(v, RefVal):
        v = v.container[v.key]
    return v


def tdiv(a: int, b: int) -> int:
    """Division truncating toward zero, as x86 `div`/`idiv` does."""
    q = abs(a) // abs(b)
    return q if (a >= 0) == (b >= 0) else -q


class Interp:
    def __init__(self, prog: L.Program, mode: str = "checked", check_contracts: bool = False,
                 fuel: int = 20000):
        self.prog = prog
        self.mode = mode
        self.check_contracts = check_contracts
        self.fuel = fuel
        self.fns = {f.name: f for f in prog.fns}
        self.depth = 0
        # Set when a specification expression has no value: a claim the checker cannot judge.
        self.spec_undefined = 0

    def tick(self, n: int = 1):
        self.fuel -= n
        if self.fuel < 0:
            raise Diverge()

    # ---- machine arithmetic ------------------------------------------------------------------

    def trap(self, why: str):
        raise Trap(why)

    def arith(self, op: str, a: int, b: int, ty: L.IntTy) -> int:
        if op in ("+", "-", "*"):
            r = a + b if op == "+" else a - b if op == "-" else a * b
            if not ty.fits(r):
                if self.mode == "checked":
                    self.trap(f"overflow {op}")
                return ty.wrap(r)
            return r
        if op in ("/", "%"):
            if b == 0:
                self.trap("division by zero")
            if ty.signed and a == ty.lo and b == -1:
                if self.mode == "checked":
                    self.trap("signed division overflow")
                return a if op == "/" else 0
            q = tdiv(a, b)
            return q if op == "/" else a - b * q
        if op in ("<<", ">>"):
            # The shift amount is a u32.
            if b >= ty.bits:
                if self.mode == "checked":
                    self.trap("shift amount")
                b &= ty.bits - 1
            if op == "<<":
                return ty.wrap(a << b)
            return a >> b  # arithmetic for negative (signed) values, logical for unsigned
        if op in ("&", "|", "^"):
            m = (1 << ty.bits) - 1
            x, y = a & m, b & m
            r = x & y if op == "&" else x | y if op == "|" else x ^ y
            return ty.wrap(r)
        raise ValueError(op)

    def wrapping(self, method: str, a: int, b: int | None, ty: L.IntTy) -> int:
        if method == "wrapping_neg":
            return ty.wrap(-a)
        if method == "wrapping_add":
            return ty.wrap(a + b)
        if method == "wrapping_sub":
            return ty.wrap(a - b)
        if method == "wrapping_mul":
            return ty.wrap(a * b)
        if method == "wrapping_div":
            if b == 0:
                self.trap("division by zero")
            return ty.wrap(tdiv(a, b))
        if method == "wrapping_rem":
            if b == 0:
                self.trap("division by zero")
            return ty.wrap(a - b * tdiv(a, b))
        if method == "wrapping_shl":
            return ty.wrap(a << (b & (ty.bits - 1)))
        if method == "wrapping_shr":
            return a >> (b & (ty.bits - 1))
        raise ValueError(method)

    def convert(self, kind: str, v, src: L.Ty, dst: L.Ty) -> int:
        v = int(v)
        if kind == "as":
            if isinstance(dst, L.IntTy) and not dst.fits(v):
                raise ValueError(f"generator made a lossy `as`: {v} {src} -> {dst}")
            return v
        if kind in ("truncate", "cast_signed", "cast_unsigned"):
            return dst.wrap(v)
        if kind == "narrow":
            if not dst.fits(v):
                if self.mode == "checked":
                    self.trap("narrow")
                return dst.wrap(v)
            return v
        raise ValueError(kind)

    # ---- expressions -------------------------------------------------------------------------

    def ev(self, e: L.Expr, env: dict):
        t = type(e)
        if t is L.Lit:
            return e.value
        if t is L.Var:
            return deref(env[e.name][0])
        if t is L.Binop:
            return self.binop(e, env)
        if t is L.Method:
            a = self.ev(e.recv, env)
            b = self.ev(e.args[0], env) if e.args else None
            return self.wrapping(e.method, a, b, e.recv.ty)
        if t is L.Unop:
            a = self.ev(e.arg, env)
            if e.op == "!":
                if isinstance(e.ty, L.BoolTy):
                    return not a
                return e.ty.wrap(~a)
            if a == e.ty.lo:
                if self.mode == "checked":
                    self.trap("negation overflow")
            return e.ty.wrap(-a)
        if t is L.Conv:
            a = self.ev(e.arg, env)
            return self.convert(e.kind, a, e.arg.ty, e.ty)
        if t is L.IfExpr:
            c = self.ev(e.cond, env)
            return self.block(e.then if c else e.els, env)
        if t is L.Call:
            return self.call_expr(e, env)
        if t is L.Deref:
            r = env[e.name][0]
            return deref(r)
        if t is L.Field:
            base = self.ev(e.base, env)
            return base[e.name]
        if t is L.TupleIdx:
            return self.ev(e.base, env)[e.idx]
        if t is L.TupleLit:
            return [copyval(self.ev(x, env)) for x in e.elems]
        if t is L.StructLit:
            vals = {}
            # Field expressions are evaluated in the order written.
            for name, x in e.fields:
                vals[name] = copyval(self.ev(x, env))
            if e.base is not None:
                base = self.ev(e.base, env)
                for name, _ in e.ty.fields:
                    if name not in vals:
                        vals[name] = copyval(base[name])
            return vals
        if t is L.EnumLit:
            v = e.ty.variant(e.variant)
            if v.kind == "record":
                got = {}
                for name, x in e.args:
                    got[name] = copyval(self.ev(x, env))
                return EnumVal(e.variant, [got[n] for n, _ in v.fields])
            return EnumVal(e.variant, [copyval(self.ev(x, env)) for x in e.args])
        if t is L.Match:
            return self.match(e, env)
        if t is L.Index:
            base = self.ev(e.base, env)
            i = self.ev(e.index, env)
            data, k = self.element(base, i)
            return data[k]
        if t is L.ArrayLit:
            return [copyval(self.ev(x, env)) for x in e.elems]
        if t is L.ArrayRep:
            v = self.ev(e.elem, env)
            return [copyval(v) for _ in range(e.n)]
        if t is L.Len:
            base = self.ev(e.base, env)
            return base.n if isinstance(base, SliceVal) else len(base)
        if t is L.AsSlice:
            base = self.ev(e.base, env)
            if isinstance(base, SliceVal):
                return base
            return SliceVal(base, 0, len(base))
        if t is L.Borrow:
            c, k = self.place(e.place, env)
            return RefVal(c, k)
        raise ValueError(f"cannot evaluate {e}")

    def element(self, base, i):
        if isinstance(base, SliceVal):
            if not 0 <= i < base.n:
                if self.mode == "checked":
                    self.trap("index")
                raise Undefined("index")
            return base.data, base.start + i
        if not 0 <= i < len(base):
            if self.mode == "checked":
                self.trap("index")
            raise Undefined("index")
        return base, i

    def binop(self, e: L.Binop, env: dict):
        op = e.op
        if op == "&&":
            return bool(self.ev(e.lhs, env)) and bool(self.ev(e.rhs, env))
        if op == "||":
            return bool(self.ev(e.lhs, env)) or bool(self.ev(e.rhs, env))
        a = self.ev(e.lhs, env)
        b = self.ev(e.rhs, env)
        if op == "==":
            return a == b
        if op == "!=":
            return a != b
        if op == "<":
            return a < b
        if op == "<=":
            return a <= b
        if op == ">":
            return a > b
        if op == ">=":
            return a >= b
        if isinstance(e.ty, L.BoolTy):
            if op == "&":
                return a & b
            if op == "|":
                return a | b
            if op == "^":
                return a ^ b
        return self.arith(op, a, b, e.ty)

    def match(self, e: L.Match, env: dict):
        v = self.ev(e.scrut, env)
        v = copyval(v)
        for pat, guard, body in e.arms:
            binds = {}
            if not self.matches(pat, v, binds):
                continue
            inner = dict(env)
            inner.update(binds)
            if guard is not None and not self.ev(guard, inner):
                continue
            return self.block(body, inner)
        raise ValueError("generator made a non-exhaustive match")

    def matches(self, pat, v, binds) -> bool:
        t = type(pat)
        if t is L.PWild:
            return True
        if t is L.PBind:
            binds[pat.name] = [copyval(v)]
            return True
        if t is L.PLit:
            return v == pat.value
        if t is L.PRange:
            return pat.lo <= v <= pat.hi
        if t is L.POr:
            return any(self.matches(p, v, binds) for p in pat.alts)
        if t is L.PTuple:
            return all(self.matches(p, x, binds) for p, x in zip(pat.elems, v))
        if t is L.PStruct:
            return all(self.matches(p, v[n], binds) for n, p in pat.fields)
        if t is L.PCtor:
            if v.variant != pat.variant:
                return False
            decl = pat.enum.variant(pat.variant)
            if decl.kind == "record":
                names = [n for n, _ in decl.fields]
                return all(self.matches(p, v.args[names.index(n)], binds) for n, p in pat.args)
            return all(self.matches(p, x, binds) for p, x in zip(pat.args, v.args))
        raise ValueError(pat)

    # ---- calls -------------------------------------------------------------------------------

    def call_expr(self, e: L.Call, env: dict):
        fn = self.fns[e.fn]
        args = []
        for p, a in zip(fn.params, e.args):
            if p.mode == "val":
                args.append(copyval(self.ev(a, env)))
            else:
                if isinstance(a, L.Borrow):
                    c, k = self.place(a.place, env)
                    args.append(RefVal(c, k))
                elif isinstance(a, L.Var):
                    cur = env[a.name][0]
                    args.append(cur if isinstance(cur, (RefVal, SliceVal)) else RefVal(env[a.name], 0))
                else:
                    args.append(self.ev(a, env))
        return self.call(fn, args)

    def call(self, fn: L.Fn, args: list):
        self.tick()
        self.depth += 1
        if self.depth > 60:
            self.depth -= 1
            raise Diverge()
        env = {p.name: [a] for p, a in zip(fn.params, args)}
        try:
            old = None
            if self.check_contracts:
                for i, r in enumerate(fn.requires):
                    if not self.spec_holds(r, env, None):
                        raise Violation("requires", fn.name, str(i))
                if fn.ensures:
                    old = {p.name: [copyval(deref(env[p.name][0]))] for p in fn.params}
            try:
                value = self.block(fn.body, env)
            except _Return as r:
                value = r.value
            if self.check_contracts:
                for i, q in enumerate(fn.ensures):
                    # By-value parameters in `ensures` name their entry values.
                    post = {p.name: (env[p.name] if p.mode != "val" else old[p.name]) for p in fn.params}
                    if not self.spec_holds(q, post, old, value):
                        raise Violation("ensures", fn.name, str(i))
            return value
        finally:
            self.depth -= 1

    # ---- statements --------------------------------------------------------------------------

    def block(self, b: L.Block, env: dict):
        scope = dict(env)
        defers = []
        try:
            for s in b.stmts:
                if type(s) is L.Defer:
                    defers.append((s.body, scope))
                    continue
                self.stmt(s, scope)
            if b.tail is not None:
                return copyval(self.ev(b.tail, scope))
            return None
        finally:
            for body, sc in reversed(defers):
                self.block(body, sc)

    def stmt(self, s, env: dict):
        t = type(s)
        if t is L.Let:
            v = self.ev(s.value, env)
            env[s.name] = [copyval(v)]
        elif t is L.Assign:
            c, k = self.place(s.place, env)
            if s.op is None:
                v = copyval(self.ev(s.value, env))
                c, k = self.place(s.place, env)
                c[k] = v
            else:
                rhs = self.ev(s.value, env)
                c, k = self.place(s.place, env)
                ty = s.place.ty
                c[k] = self.arith(s.op, c[k], rhs, ty) if isinstance(ty, L.IntTy) else (
                    c[k] & rhs if s.op == "&" else c[k] | rhs if s.op == "|" else c[k] ^ rhs)
        elif t is L.If:
            if self.ev(s.cond, env):
                self.block(s.then, env)
            elif s.els is not None:
                self.block(s.els, env)
        elif t is L.IfLet:
            v = copyval(self.ev(s.value, env))
            binds = {}
            if self.matches(s.pat, v, binds):
                inner = dict(env)
                inner.update(binds)
                self.block(s.then, inner)
            elif s.els is not None:
                self.block(s.els, env)
        elif t is L.LetPat:
            v = copyval(self.ev(s.value, env))
            binds = {}
            if not self.matches(s.pat, v, binds):
                raise ValueError("refutable let pattern")
            env.update(binds)
        elif t is L.While:
            self.loop_while(s, env)
        elif t is L.For:
            self.loop_for(s, env)
        elif t is L.Loop:
            while True:
                self.tick()
                try:
                    self.block(s.body, env)
                except _Break:
                    break
                except _Continue:
                    continue
        elif t is L.Break:
            raise _Break()
        elif t is L.Continue:
            raise _Continue()
        elif t is L.Return:
            raise _Return(None if s.value is None else copyval(self.ev(s.value, env)))
        elif t is L.Assert:
            if self.check_contracts and not self.spec_holds(s.cond, env, None):
                raise Violation("assert", "?")
        elif t is L.ExprStmt:
            self.ev(s.expr, env)
        else:
            raise ValueError(s)

    def check_invariants(self, invariants, env):
        if self.check_contracts:
            for i, inv in enumerate(invariants):
                if not self.spec_holds(inv, env, None):
                    raise Violation("invariant", "?", str(i))

    def loop_while(self, s: L.While, env: dict):
        last = None
        while True:
            self.tick()
            self.check_invariants(s.invariants, env)
            if not self.ev(s.cond, env):
                break
            if self.check_contracts and s.decreases is not None:
                m = self.spec_value(s.decreases, env, None)
                if m < 0 or (last is not None and m >= last):
                    raise Violation("decreases", "?")
                last = m
            try:
                self.block(s.body, env)
            except _Break:
                break
            except _Continue:
                continue

    def loop_for(self, s: L.For, env: dict):
        lo = self.ev(s.lo, env)
        hi = self.ev(s.hi, env)
        i = lo
        while True:
            self.tick()
            inner = dict(env)
            inner[s.var] = [i]
            self.check_invariants(s.invariants, inner)
            if i >= hi:
                break
            try:
                self.block(s.body, inner)
            except _Break:
                break
            except _Continue:
                pass
            i += 1

    # ---- places ------------------------------------------------------------------------------

    def place(self, e: L.Expr, env: dict):
        t = type(e)
        if t is L.Var:
            box = env[e.name]
            if isinstance(box[0], RefVal):
                return box[0].container, box[0].key
            return box, 0
        if t is L.Deref:
            r = env[e.name][0]
            if isinstance(r, RefVal):
                return r.container, r.key
            return env[e.name], 0
        if t is L.Field:
            c, k = self.place(e.base, env)
            return deref(c[k]), e.name
        if t is L.TupleIdx:
            c, k = self.place(e.base, env)
            return deref(c[k]), e.idx
        if t is L.Index:
            c, k = self.place(e.base, env)
            base = deref(c[k])
            i = self.ev(e.index, env)
            return self.element(base, i)
        raise ValueError(f"not a place: {e}")

    # ---- specifications ----------------------------------------------------------------------

    def spec_holds(self, e, env, old, result=None) -> bool:
        try:
            return bool(self.spec_value(e, env, old, result))
        except SpecUndef:
            self.spec_undefined += 1
            return True

    def spec_value(self, e, env, old, result=None):
        """The value of a specification expression, in the mathematical integers."""
        t = type(e)
        if t is L.Lit:
            return e.value
        if t is L.Var:
            return deref(env[e.name][0])
        if t is L.Deref:
            return deref(env[e.name][0])
        if t is L.ResultVar:
            return result
        if t is L.Old:
            inner = e.arg
            if isinstance(inner, (L.Var, L.Deref)):
                return old[inner.name][0]
            raise ValueError("old() of a non-variable")
        if t is L.Unop:
            a = self.spec_value(e.arg, env, old, result)
            if e.op == "!":
                if isinstance(e.ty, L.BoolTy):
                    return not a
                return e.ty.wrap(~a)
            return -a
        if t is L.Binop:
            op = e.op
            if op == "&&":
                return bool(self.spec_value(e.lhs, env, old, result)) and bool(self.spec_value(e.rhs, env, old, result))
            if op == "||":
                return bool(self.spec_value(e.lhs, env, old, result)) or bool(self.spec_value(e.rhs, env, old, result))
            if op == "==>":
                return (not self.spec_value(e.lhs, env, old, result)) or bool(self.spec_value(e.rhs, env, old, result))
            a = self.spec_value(e.lhs, env, old, result)
            b = self.spec_value(e.rhs, env, old, result)
            if op == "==":
                return a == b
            if op == "!=":
                return a != b
            if op == "<":
                return a < b
            if op == "<=":
                return a <= b
            if op == ">":
                return a > b
            if op == ">=":
                return a >= b
            if op == "+":
                return a + b
            if op == "-":
                return a - b
            if op == "*":
                return a * b
            if op in ("/", "%"):
                if b == 0:
                    raise SpecUndef()
                q = tdiv(a, b)
                return q if op == "/" else a - b * q
            if op in ("<<", ">>"):
                ty = e.ty
                if not isinstance(ty, L.IntTy) or b < 0 or b >= ty.bits:
                    raise SpecUndef()
                return ty.wrap(a << b) if op == "<<" else a >> b
            if op in ("&", "|", "^"):
                if isinstance(e.ty, L.BoolTy):
                    return a & b if op == "&" else a | b if op == "|" else a ^ b
                m = (1 << e.ty.bits) - 1
                x, y = a & m, b & m
                return e.ty.wrap(x & y if op == "&" else x | y if op == "|" else x ^ y)
            raise ValueError(op)
        if t is L.Method:
            a = self.spec_value(e.recv, env, old, result)
            b = self.spec_value(e.args[0], env, old, result) if e.args else None
            if e.method in ("wrapping_div", "wrapping_rem") and b == 0:
                raise SpecUndef()
            return self.wrapping(e.method, a, b, e.recv.ty)
        if t is L.Conv:
            a = self.spec_value(e.arg, env, old, result)
            if e.kind == "as":
                if e.ty is L.SPECINT:
                    return int(a)
                if isinstance(e.ty, L.IntTy) and not e.ty.fits(int(a)):
                    raise SpecUndef()
                return int(a)
            return e.ty.wrap(int(a))
        if t is L.IfExpr:
            c = self.spec_value(e.cond, env, old, result)
            br = e.then if c else e.els
            if br.stmts:
                raise ValueError("statements in a spec if")
            return self.spec_value(br.tail, env, old, result)
        if t is L.Field:
            return self.spec_value(e.base, env, old, result)[e.name]
        if t is L.TupleIdx:
            return self.spec_value(e.base, env, old, result)[e.idx]
        if t is L.Index:
            base = self.spec_value(e.base, env, old, result)
            i = self.spec_value(e.index, env, old, result)
            if isinstance(base, SliceVal):
                if not 0 <= i < base.n:
                    raise SpecUndef()
                return base.data[base.start + i]
            if not 0 <= i < len(base):
                raise SpecUndef()
            return base[i]
        if t is L.Len:
            base = self.spec_value(e.base, env, old, result)
            return base.n if isinstance(base, SliceVal) else len(base)
        if t is L.Call:
            # A ghost function used in a specification: its body in the mathematical integers.
            fn = self.fns[e.fn]
            inner = {p.name: [self.spec_value(a, env, old, result)] for p, a in zip(fn.params, e.args)}
            self.tick()
            for r in fn.requires:
                if not self.spec_holds(r, inner, None):
                    raise SpecUndef()
            if fn.body.stmts:
                raise ValueError("statements in a ghost fn")
            return self.spec_value(fn.body.tail, inner, None)
        raise ValueError(f"cannot evaluate spec {e}")


def run_main(prog: L.Program, expected: list, mode: str = "checked", fuel: int = 200000):
    """The outcome of the program printed by emit.py: ("exit", k) or ("trap", why)."""
    it = Interp(prog, mode=mode, fuel=fuel)
    try:
        for k, (chk, want) in enumerate(zip(prog.checks, expected)):
            if not chk.positive and (not chk.negate or want[0] == want[1]):
                continue
            v = it.ev(chk.call, {})
            if chk.positive and v != want[0]:
                return ("exit", chk.code if chk.code is not None else (k % 250) + 1)
            if chk.negate and v == want[1]:
                return ("exit", 251)
        return ("exit", 0)
    except Trap as t:
        return ("trap", str(t))


def expected_values(prog: L.Program, fuel: int = 20000):
    """For each check, (the value the call returns, a different value), by the checked reference.
    A check that traps gets placeholder values: the program stops there."""
    out = []
    for chk in prog.checks:
        it = Interp(prog, mode="checked", fuel=fuel)
        try:
            v = it.ev(chk.call, {})
        except Trap:
            v = False if isinstance(chk.call.ty, L.BoolTy) else 0
        if isinstance(v, bool):
            wrong = not v
        else:
            ty = chk.call.ty
            wrong = ty.wrap(v + 1) if isinstance(ty, L.IntTy) else v
        out.append((v, wrong))
    return out
