"""Small functions with contracts, in the fragment the prover handles.

Nothing here has to be true: the reference interpreter decides which clauses hold. Bounds are
usually measured on sample inputs and then nudged, so about half of the clauses sit exactly on the
line between true and false.
"""
from __future__ import annotations

import random

from . import lang as L
from .interp import Diverge, Interp, RefVal, SliceVal, Trap, Violation

UNSIGNED = [L.U8, L.U16, L.U32, L.U64]


def lit(ty, v):
    return L.Lit(ty, v)


def var(name, ty):
    return L.Var(ty, name)


def bop(op, a, b, ty=None):
    if ty is None:
        ty = L.BOOL if op in ("==", "!=", "<", "<=", ">", ">=", "&&", "||", "==>") else a.ty
    return L.Binop(ty, op, a, b)


def rvar(ty):
    return L.ResultVar(ty, "r")


def subst(x, m: dict):
    """A copy of the tree `x` with each variable named in `m` replaced by its expression."""
    if isinstance(x, L.Var) and x.name in m:
        return L.clone(m[x.name])
    if isinstance(x, list):
        return [subst(y, m) for y in x]
    if isinstance(x, tuple):
        return tuple(subst(y, m) for y in x)
    if isinstance(x, L.Ty) or not hasattr(x, "__dataclass_fields__"):
        return x
    new = object.__new__(type(x))
    for f in x.__dataclass_fields__:
        setattr(new, f, subst(getattr(x, f), m))
    return new


def var_names(x) -> set:
    """The variables an expression reads."""
    if isinstance(x, L.Var):
        return {x.name}
    if isinstance(x, (list, tuple)):
        return set().union(*(var_names(y) for y in x))
    if isinstance(x, L.Ty) or not hasattr(x, "__dataclass_fields__"):
        return set()
    return set().union(*(var_names(getattr(x, f)) for f in x.__dataclass_fields__))


class Spec:
    """The generated program and the function whose contract is under test."""

    def __init__(self, prog, target, shape):
        self.prog = prog
        self.target = target
        self.shape = shape


def constants_of(prog: L.Program) -> list:
    out: set = set()

    def walk(x):
        if isinstance(x, L.Lit):
            if isinstance(x.value, int) and not isinstance(x.value, bool):
                out.add(x.value)
            return
        if isinstance(x, (L.Ty, str, int, bool)) or x is None:
            return
        if isinstance(x, (list, tuple)):
            for y in x:
                walk(y)
            return
        if hasattr(x, "__dataclass_fields__"):
            for f in x.__dataclass_fields__:
                if f != "ty":
                    walk(getattr(x, f))
        if isinstance(x, L.ArrayRep):
            out.add(x.n)

    for f in prog.fns:
        walk(f.requires)
        walk(f.ensures)
        walk(f.body)
    return sorted(out)


def domain(ty, consts, rng, extra=4) -> list:
    """Sample values of a parameter type: the ends, the constants of the program and neighbours."""
    if isinstance(ty, L.BoolTy):
        return [False, True]
    if isinstance(ty, L.IntTy):
        s = {0, 1, 2, 3, ty.hi, ty.hi - 1, ty.hi // 2, ty.hi // 2 + 1, ty.lo, ty.lo + 1}
        for k in consts:
            for d in (-1, 0, 1):
                if ty.lo <= k + d <= ty.hi:
                    s.add(k + d)
        for _ in range(extra):
            s.add(rng.randint(ty.lo, ty.hi))
            s.add(rng.randint(0, min(ty.hi, 300)))
        return sorted(s)
    if isinstance(ty, L.TupleTy):
        cols = [domain(t, consts, rng, 1) for t in ty.elems]
        return [[rng.choice(c) for c in cols] for _ in range(40)]
    if isinstance(ty, L.StructTy):
        cols = [(n, domain(t, consts, rng, 1)) for n, t in ty.fields]
        return [{n: rng.choice(c) for n, c in cols} for _ in range(40)]
    if isinstance(ty, L.EnumTy):
        from .interp import EnumVal

        out = []
        for v in ty.variants:
            cols = [domain(t, consts, rng, 1) for _, t in v.fields]
            for _ in range(1 if not cols else 16):
                out.append(EnumVal(v.name, [rng.choice(c) for c in cols]))
        return out
    if isinstance(ty, L.ArrayTy):
        col = domain(ty.elem, consts, rng, 1)
        return [[rng.choice(col) for _ in range(ty.n)] for _ in range(40)]
    if isinstance(ty, L.SliceTy):
        col = domain(ty.elem, consts, rng, 1)
        out = []
        for n in (0, 1, 2, 3, 5, 8):
            for _ in range(5):
                out.append([rng.choice(col) for _ in range(n)])
        return out
    raise ValueError(ty)


def sample_inputs(prog, fn: L.Fn, rng, limit=1500) -> list:
    consts = constants_of(prog)
    doms = [domain(p.ty, consts, rng) for p in fn.params]
    total = 1
    for d in doms:
        total *= len(d)
    if total <= limit:
        out = [[]]
        for d in doms:
            out = [o + [x] for o in out for x in d]
        return out
    out = []
    for _ in range(limit):
        out.append([rng.choice(d) for d in doms])
    return out


def exhaustive_inputs(fn: L.Fn) -> list | None:
    """Every input, when the parameters are few and narrow enough."""
    size = 1
    doms = []
    for p in fn.params:
        if isinstance(p.ty, L.BoolTy):
            doms.append([False, True])
        elif isinstance(p.ty, L.IntTy) and p.ty.bits == 8:
            doms.append(list(range(p.ty.lo, p.ty.hi + 1)))
        else:
            return None
        size *= len(doms[-1])
        if size > 70000:
            return None
    out = [[]]
    for d in doms:
        out = [o + [x] for o in out for x in d]
    return out


def wrap_arg(p: L.Param, v):
    from .interp import copyval

    if isinstance(p.ty, L.SliceTy):
        data = copyval(v)
        return SliceVal(data, 0, len(data))
    return copyval(v)


def judge(prog, fn: L.Fn, inputs: list) -> tuple:
    """(witness or None, satisfying inputs). A witness is (args, kind, detail) where the contract
    of `fn` or an operation below it fails; by-value parameters only."""
    ok = []
    for args in inputs:
        it = Interp(prog, mode="checked", check_contracts=True, fuel=5000)
        env = {p.name: [wrap_arg(p, a)] for p, a in zip(fn.params, args)}
        try:
            if not all(it.spec_holds(r, env, None) for r in fn.requires):
                continue
            it.call(fn, [wrap_arg(p, a) for p, a in zip(fn.params, args)])
            ok.append(args)
        except Violation as v:
            return (args, v.kind, v.where), ok
        except Trap as t:
            return (args, "trap", str(t)), ok
        except Diverge:
            continue
    return None, ok


class ContractGen:
    def __init__(self, seed: int, shapes: tuple | None = None):
        self.rng = random.Random(seed * 7919 + 17)
        self.shapes = shapes  # restrict `candidate` to these `shape_*`; None: the usual mix

    # ---- helpers ----------------------------------------------------------------------------

    def const(self, ty, small=True) -> int:
        r = self.rng
        x = r.random()
        if x < 0.55:
            return r.randint(0, 12)
        if x < 0.75:
            return r.choice([15, 16, 31, 32, 63, 64, 100, 127, 128, 200, 255]) if ty.bits >= 8 else 1
        if x < 0.85:
            return ty.hi - r.randint(0, 3)
        if x < 0.93:
            return ty.hi // 2 + r.randint(-2, 2)
        return r.randint(0, ty.hi if not small else min(ty.hi, 100000))

    def requires_for(self, params, ty) -> list:
        r = self.rng
        out = []
        for p in params:
            if r.random() < 0.55:
                k = self.const(ty)
                out.append(bop(r.choice(["<=", "<"]), var(p.name, ty), lit(ty, max(k, 1))))
        if len(params) >= 2 and r.random() < 0.3:
            a, b = r.sample(params, 2)
            out.append(bop(r.choice(["<=", "<", "!="]), var(a.name, ty), var(b.name, ty)))
        for p in params:
            if r.random() < 0.15:
                out.append(bop(">", var(p.name, ty), lit(ty, r.randint(0, 3))))
        return out

    def atom(self, ty, names) -> L.Expr:
        r = self.rng
        if names and r.random() < 0.75:
            return var(r.choice(names), ty)
        return lit(ty, min(self.const(ty), ty.hi))

    def cond(self, ty, names) -> L.Expr:
        r = self.rng
        c = bop(r.choice(["<", "<=", ">", ">=", "==", "!="]), self.atom(ty, names), self.atom(ty, names))
        if r.random() < 0.15:
            c = bop(r.choice(["&&", "||"]), c, self.cond(ty, names))
        elif r.random() < 0.07:
            c = L.Unop(L.BOOL, "!", c)
        return c

    def arith(self, ty, names, depth) -> L.Expr:
        r = self.rng
        if depth == 0 or r.random() < 0.2:
            return self.atom(ty, names)
        k = r.random()
        if k < 0.6:
            op = r.choice(["+", "+", "-", "-", "*", "/", "%", "&", "|", "^", ">>", "<<"])
            a = self.arith(ty, names, depth - 1)
            if op in (">>", "<<"):
                b = lit(L.U32, r.choice([0, 1, 2, 3, 7, ty.bits - 1, r.randint(0, ty.bits - 1)]))
                return bop(op, a, b, ty)
            if op in ("/", "%") and r.random() < 0.5:
                return bop(op, a, lit(ty, r.randint(1, 7)), ty)
            return bop(op, a, self.arith(ty, names, depth - 1), ty)
        if k < 0.72:
            m = r.choice(["wrapping_add", "wrapping_sub", "wrapping_mul"])
            return L.Method(ty, m, var(r.choice(names), ty), [self.arith(ty, names, depth - 1)])
        if k < 0.9:
            return L.IfExpr(ty, self.cond(ty, names), L.Block([], self.arith(ty, names, depth - 1)),
                            L.Block([], self.arith(ty, names, depth - 1)))
        wider = [t for t in UNSIGNED if t.bits > ty.bits]
        if wider:
            w = r.choice(wider)
            inner = self.arith(ty, names, depth - 1)
            return L.Conv(ty, "truncate", L.Conv(w, "as", inner))
        narrower = [t for t in UNSIGNED if t.bits < ty.bits]
        n = r.choice(narrower)
        kind = r.choice(["truncate", "narrow"])
        return L.Conv(ty, "as", L.Conv(n, kind, self.arith(ty, names, depth - 1)))

    def spec_of(self, e, env) -> L.Expr:
        """`e` as a specification expression, with let-bound names replaced by their values."""
        t = type(e)
        if t is L.Var and e.name in env:
            return env[e.name]
        if t in (L.Var, L.Lit):
            return e
        if t is L.Binop:
            return L.Binop(e.ty, e.op, self.spec_of(e.lhs, env), self.spec_of(e.rhs, env))
        if t is L.Unop:
            return L.Unop(e.ty, e.op, self.spec_of(e.arg, env))
        if t is L.Method:
            return L.Method(e.ty, e.method, self.spec_of(e.recv, env), [self.spec_of(a, env) for a in e.args])
        if t is L.IfExpr:
            return L.IfExpr(e.ty, self.spec_of(e.cond, env), L.Block([], self.spec_of(e.then.tail, env)),
                            L.Block([], self.spec_of(e.els.tail, env)))
        raise KeyError("no specification form")

    def measured(self, prog, fn) -> list:
        """The results `fn` returns on sample inputs satisfying its requires."""
        rng = random.Random(self.rng.random())
        out = []
        for args in sample_inputs(prog, fn, rng, 300):
            it = Interp(prog, mode="checked", fuel=3000)
            env = {p.name: [wrap_arg(p, a)] for p, a in zip(fn.params, args)}
            if not all(it.spec_holds(q, env, None) for q in fn.requires):
                continue
            try:
                out.append((args, it.call(fn, [wrap_arg(p, a) for p, a in zip(fn.params, args)])))
            except (Trap, Diverge):
                continue
        return out

    def ensures_for(self, prog, fn, body_spec, ty, names) -> list:
        r = self.rng
        res = self.measured(prog, fn)
        values = [v for _, v in res if isinstance(v, int) and not isinstance(v, bool)]
        out = []
        for _ in range(r.choice([1, 1, 1, 2, 3])):
            k = r.random()
            if k < 0.3 and body_spec is not None:
                e = bop("==", rvar(ty), body_spec)
                if r.random() < 0.2:
                    e = bop("==", rvar(ty), bop(r.choice(["+", "-"]), body_spec, lit(ty, 1), ty))
                out.append(e)
            elif k < 0.6 and values:
                op = r.choice(["<=", ">=", "<", ">"])
                edge = max(values) if op in ("<=", "<") else min(values)
                nudge = r.choice([0, 0, 0, 1, -1])
                if op == "<":
                    edge += 1
                elif op == ">":
                    edge -= 1
                edge = min(max(edge + nudge, 0), ty.hi)
                out.append(bop(op, rvar(ty), lit(ty, edge)))
            elif k < 0.85:
                name = r.choice(names)
                out.append(bop(r.choice(["<=", ">=", "<", ">", "==", "!="]), rvar(ty), var(name, ty)))
            else:
                guard = self.cond(ty, names)
                name = r.choice(names)
                rel = bop(r.choice(["<=", ">=", "=="]), rvar(ty), r.choice([var(name, ty), lit(ty, self.const(ty))]))
                out.append(bop("==>", guard, rel))
        return out

    # ---- shapes -----------------------------------------------------------------------------

    def shape_expr(self) -> Spec:
        r = self.rng
        ty = r.choice(UNSIGNED)
        params = [L.Param(n, ty) for n in ["a", "b", "c"][: r.choice([1, 2, 2, 2, 3])]]
        names = [p.name for p in params]
        fn = L.Fn("g", params, ty, L.Block([]))
        fn.requires = self.requires_for(params, ty)
        env: dict = {}
        stmts = []
        local = list(names)
        for i in range(r.choice([0, 0, 1, 2])):
            e = self.arith(ty, local, 2)
            name = f"x{i}"
            stmts.append(L.Let(name, ty, e))
            try:
                env[name] = self.spec_of(e, env)
            except KeyError:
                env[name] = None
            local.append(name)
        tail = self.arith(ty, local, 2)
        fn.body = L.Block(stmts, tail)
        prog = L.Program([], [], [fn], [])
        try:
            body_spec = self.spec_of(tail, env)
            if any(v is None for v in env.values()):
                body_spec = None
        except KeyError:
            body_spec = None
        fn.ensures = self.ensures_for(prog, fn, body_spec, ty, names)
        if r.random() < 0.25:
            cond = self.cond(ty, local)
            fn.body.stmts.insert(r.randint(0, len(fn.body.stmts)) if not stmts else len(fn.body.stmts),
                                 L.Assert(cond))
        return Spec(prog, "g", "expr")

    def shape_loop(self) -> Spec:
        r = self.rng
        ty = r.choice(UNSIGNED)
        bound = r.choice([3, 7, 10, 50, 100, 127, 200, 255])
        bound = min(bound, ty.hi)
        n = var("n", ty)
        i, s = var("i", ty), var("s", ty)
        start = r.choice([0, 0, 0, 0, 0, 1, 2])
        step = r.choice([1, 1, 1, 1, 2, 3])
        s0 = r.choice([0, 0, 0, 0, 1, 5])
        kind = r.choice(["count", "count", "accum", "down", "break", "return"])
        fn = L.Fn("g", [L.Param("n", ty)], ty, L.Block([]))
        fn.requires = [bop("<=", n, lit(ty, bound))]
        if r.random() < 0.1:
            fn.requires = []
        incr = L.Assign(s, bop("+", s, lit(ty, step), ty))
        bump = L.Assign(i, bop("+", i, lit(ty, 1), ty))
        inv_bound = bop("<=", i, n)
        dec = bop("-", n, i, ty)
        lin = bop("*", i, lit(ty, step), ty) if step != 1 else i
        lin = bop("+", lin, lit(ty, s0), ty) if s0 else lin
        rel = bop(r.choice(["==", "==", "==", "<=", ">="]), s, lin)
        if r.random() < 0.15:
            rel = bop("==", s, bop("+", lin, lit(ty, 1), ty))
        invs = [inv_bound, rel]
        cond = bop("<", i, n)
        body = [incr, bump]
        stmts = [L.Let("i", ty, lit(ty, start), True), L.Let("s", ty, lit(ty, s0), True)]
        if kind == "accum":
            body = [L.Assign(s, bop("+", s, i, ty)), bump]
            invs = [inv_bound, bop("<=", s, bop("*", i, lit(ty, bound), ty))]
        elif kind == "down":
            stmts = [L.Let("i", ty, n, True), L.Let("s", ty, lit(ty, s0), True)]
            cond = bop(">", i, lit(ty, start))
            body = [incr, L.Assign(i, bop("-", i, lit(ty, 1), ty))]
            invs = [bop("<=", i, n), bop("==", s, bop("+", bop("*", bop("-", n, i, ty), lit(ty, step), ty), lit(ty, s0), ty))]
            dec = i
        elif kind == "break":
            stop = r.randint(0, 9)
            body = [L.If(bop("==", i, lit(ty, stop)), L.Block([L.Break()])), incr, bump]
        elif kind == "return":
            stop = r.randint(0, 9)
            body = [L.If(bop("==", i, lit(ty, stop)), L.Block([L.Return(s)])), incr, bump]
        if r.random() < 0.12:
            invs = invs[:1]
        if r.random() < 0.08:
            dec = r.choice([n, i, lit(ty, 1)])
        if r.random() < 0.1:
            body = list(reversed(body))
        if r.random() < 0.15:
            body.insert(0, L.Assert(bop(r.choice(["<", "<="]), i, n)))
        stmts.append(L.While(cond, invs, dec, L.Block(body)))
        fn.body = L.Block(stmts, s)
        prog = L.Program([], [], [fn], [])
        res = self.measured(prog, fn)
        total = bop("+", bop("*", n, lit(ty, step), ty), lit(ty, s0), ty)
        choices = [bop("==", rvar(ty), total), bop("<=", rvar(ty), total), bop(">=", rvar(ty), lit(ty, s0))]
        values = [v for _, v in res]
        if values:
            choices.append(bop("<=", rvar(ty), lit(ty, min(max(values) - r.choice([0, 0, 1]), ty.hi) if max(values) > 0 else 0)))
        if kind == "down" and start:
            choices.append(bop("<=", rvar(ty), total))
        fn.ensures = [r.choice(choices)]
        return Spec(prog, "g", "loop-" + kind)

    def shape_call(self) -> Spec:
        r = self.rng
        ty = r.choice(UNSIGNED)
        sub = ContractGen(r.randrange(1 << 30))
        h_params = [L.Param("x", ty), L.Param("y", ty)]
        h = L.Fn("h", h_params, ty, L.Block([]))
        h.requires = sub.requires_for(h_params, ty)
        h.body = L.Block([], sub.arith(ty, ["x", "y"], 2))
        hp = L.Program([], [], [h], [])
        try:
            spec = sub.spec_of(h.body.tail, {})
        except KeyError:
            spec = None
        h.ensures = sub.ensures_for(hp, h, spec, ty, ["x", "y"])
        params = [L.Param(n, ty) for n in ["a", "b"][: r.choice([1, 2])]]
        names = [p.name for p in params]
        g = L.Fn("g", params, ty, L.Block([]))
        g.requires = self.requires_for(params, ty)
        call = L.Call(ty, "h", [self.arith(ty, names, 1), self.arith(ty, names, 1)])
        stmts = [L.Let("y", ty, call)]
        if r.random() < 0.3:
            stmts.append(L.Let("z", ty, L.Call(ty, "h", [var("y", ty), self.atom(ty, names)])))
        last = stmts[-1].name
        tail = var(last, ty) if r.random() < 0.6 else self.arith(ty, names + [last], 1)
        g.body = L.Block(stmts, tail)
        prog = L.Program([], [], [h, g], [])
        g.ensures = self.ensures_for(prog, g, None, ty, names)
        return Spec(prog, "g", "call")

    def shape_data(self) -> Spec:
        r = self.rng
        ty = r.choice(UNSIGNED)
        kind = r.choice(["struct", "tuple", "enum", "array", "slice"])
        params = [L.Param(n, ty) for n in ["a", "b"]]
        a, b = var("a", ty), var("b", ty)
        fn = L.Fn("g", params, ty, L.Block([]))
        fn.requires = self.requires_for(params, ty)
        structs, enums = [], []
        if kind == "struct":
            st = L.StructTy("P", (("x", ty), ("y", ty)))
            structs = [st]
            e1, e2 = self.arith(ty, ["a", "b"], 1), self.arith(ty, ["a", "b"], 1)
            order = [("x", e1), ("y", e2)]
            if r.random() < 0.5:
                order.reverse()
            fn.ret = st
            fn.body = L.Block([], L.StructLit(st, order))
            res = rvar(st)
            x, y = L.Field(ty, res, "x"), L.Field(ty, res, "y")
            fn.ensures = [bop(r.choice(["==", "<=", ">="]), x, r.choice([e1, e2, a, b])),
                          bop(r.choice(["==", "<=", ">=", "!="]), y, r.choice([e1, e2, a, b]))]
            if r.random() < 0.5:
                # A caller reads the fields through the callee's ensures.
                p = var("p", st)
                pick = r.choice(["x", "y"])
                g = L.Fn("k", list(params), ty, L.Block(
                    [L.Let("p", st, L.Call(st, "g", [a, b]))], L.Field(ty, p, pick)))
                g.requires = L.clone(fn.requires)
                g.ensures = [bop(r.choice(["==", "<=", ">="]), rvar(ty), r.choice([e1 if pick == "x" else e2, a, b]))]
                prog = L.Program(structs, enums, [fn, g], [])
                return Spec(prog, "k", "struct-call")
        elif kind == "tuple":
            tt = L.TupleTy((ty, ty))
            e1, e2 = self.arith(ty, ["a", "b"], 1), self.arith(ty, ["a", "b"], 1)
            fn.ret = tt
            fn.body = L.Block([], L.TupleLit(tt, [e1, e2]))
            res = rvar(tt)
            fn.ensures = [bop(r.choice(["==", "<=", ">="]), L.TupleIdx(ty, res, 0), r.choice([e1, e2, a, b])),
                          bop(r.choice(["==", "<=", ">="]), L.TupleIdx(ty, res, 1), r.choice([e1, e2, a, b]))]
        elif kind == "enum":
            en = L.EnumTy("E", (L.Variant("A", "unit", ()), L.Variant("B", "tuple", ((None, ty),)),
                                L.Variant("C", "tuple", ((None, ty), (None, ty)))))
            enums = [en]
            e1 = self.arith(ty, ["b", "v"], 1)
            e2 = self.arith(ty, ["w", "v"], 1)
            default = self.atom(ty, ["a", "b"])
            arms = [(L.PCtor(en, "A", []), None, L.Block([], default)),
                    (L.PCtor(en, "B", [L.PBind("v", ty)]), None, L.Block([], e1)),
                    (L.PCtor(en, "C", [L.PBind("v", ty), L.PBind("w", ty)]), None, L.Block([], e2))]
            r.shuffle(arms)
            scrut = L.Var(en, "e")
            fn.params = [L.Param("e", en), L.Param("a", ty), L.Param("b", ty)]
            fn.body = L.Block([], L.Match(ty, scrut, arms))
            prog = L.Program(structs, enums, [fn], [])
            res = self.measured(prog, fn)
            values = [v for _, v in res]
            fn.ensures = [bop(r.choice(["<=", ">="]), rvar(ty), r.choice([a, b]))]
            if values:
                edge = r.choice([max(values), max(values) - 1])
                fn.ensures = [bop("<=", rvar(ty), lit(ty, max(min(edge, ty.hi), 0)))]
            return Spec(prog, "g", "enum")
        elif kind == "array":
            size = r.choice([1, 2, 3, 4])
            at = L.ArrayTy(ty, size)
            idx = L.Param("i", L.USIZE)
            iv = var("i", L.USIZE)
            fn.params = [idx] + params
            bound = lit(L.USIZE, size + r.choice([0, 0, 0, 1, -1]) if size > 1 else size)
            fn.requires = fn.requires + [bop(r.choice(["<", "<", "<="]), iv, bound)]
            arr = var("arr", at)
            init = L.ArrayLit(at, [self.atom(ty, ["a", "b"]) for _ in range(size)])
            if r.random() < 0.3:
                init = L.ArrayRep(at, self.atom(ty, ["a", "b"]), size)
            stmts = [L.Let("arr", at, init, True)]
            written = self.atom(ty, ["a", "b"])
            if r.random() < 0.7:
                stmts.append(L.Assign(L.Index(ty, arr, iv), written))
            read = L.Index(ty, arr, r.choice([iv, iv, lit(L.USIZE, r.randint(0, size - 1))]))
            fn.body = L.Block(stmts, read)
            prog = L.Program(structs, enums, [fn], [])
            fn.ensures = [bop(r.choice(["==", "<=", ">="]), rvar(ty), r.choice([written, a, b]))]
            return Spec(prog, "g", "array")
        else:
            sl = L.SliceTy(ty)
            s = var("s", sl)
            ln = L.Len(L.USIZE, s)
            fn.params = [L.Param("s", sl, "ref"), L.Param("i", L.USIZE)]
            iv = var("i", L.USIZE)
            fn.requires = [bop(r.choice(["<", "<", "<="]), iv, ln)]
            fn.body = L.Block([], L.Index(ty, s, iv))
            fn.ensures = [bop(r.choice(["==", "<=", ">="]), rvar(ty), r.choice([L.Index(ty, s, iv), lit(ty, 0)]))]
        prog = L.Program(structs, enums, [fn], [])
        return Spec(prog, "g", kind)

    # ---- `&mut` ------------------------------------------------------------------------------

    def runs(self, prog, fn) -> list:
        """(entry values, values behind the `&mut` parameters on return, result) on sample inputs
        satisfying the requires."""
        rng = random.Random(self.rng.random())
        out = []
        for args in sample_inputs(prog, fn, rng, 300):
            it = Interp(prog, mode="checked", fuel=3000)
            env = {p.name: [wrap_arg(p, a)] for p, a in zip(fn.params, args)}
            if not all(it.spec_holds(q, env, None) for q in fn.requires):
                continue
            boxes = {p.name: [wrap_arg(p, a)] for p, a in zip(fn.params, args)}
            try:
                res = it.call(fn, [RefVal(boxes[p.name], 0) if p.mode == "mut" else boxes[p.name][0]
                                   for p in fn.params])
            except (Trap, Diverge):
                continue
            entry = {p.name: a for p, a in zip(fn.params, args)}
            out.append((entry, {n: box[0] for n, box in boxes.items()}, res))
        return out

    def holds_on(self, prog, fn, clause, runs) -> bool:
        for entry, last, res in runs:
            it = Interp(prog, mode="checked", fuel=3000)
            post = {p.name: [wrap_arg(p, last[p.name] if p.mode == "mut" else entry[p.name])] for p in fn.params}
            old = {p.name: [wrap_arg(p, entry[p.name])] for p in fn.params}
            if not it.spec_holds(clause, post, old, res):
                return False
        return True

    def known(self, e, env: dict):
        """`e` in terms of the entry values, or None when some part of it has no such form."""
        if any(n in env and env[n] is None for n in var_names(e)):
            return None
        try:
            return self.spec_of(e, env)
        except KeyError:
            return None

    def step_arith(self, ty, names) -> L.Expr:
        """Arithmetic that mostly cannot trap, so most bodies are safe under a loose `requires`."""
        r = self.rng
        k = r.random()
        if k < 0.25:
            return self.atom(ty, names)
        if k < 0.45:
            m = r.choice(["wrapping_add", "wrapping_sub", "wrapping_mul"])
            return L.Method(ty, m, var(r.choice(names), ty), [self.atom(ty, names)])
        if k < 0.6:
            return bop(r.choice(["&", "|", "^"]), self.atom(ty, names), self.atom(ty, names), ty)
        if k < 0.68:
            return bop(r.choice(["/", "%"]), self.atom(ty, names), lit(ty, r.randint(1, 7)), ty)
        if k < 0.74:
            return bop(">>", self.atom(ty, names), lit(L.U32, r.randint(0, ty.bits - 1)), ty)
        if k < 0.86:
            return bop("+", self.atom(ty, names), lit(ty, r.randint(0, 3)), ty)
        return self.arith(ty, names, 1)

    def mut_body(self, ty, muts, now, was, ret) -> tuple:
        """(statements, tail, value of each `&mut` referent in terms of the entry values) over the
        names `muts` and `k`."""
        r = self.rng
        env = {m: was[m] for m in muts}
        env["k"] = var("k", ty)
        names = muts + ["k"]
        stmts: list = []
        for i in range(r.choice([1, 1, 2, 2, 3])):
            w = r.random()
            m = r.choice(muts)
            if w < 0.55:
                e = self.step_arith(ty, names)
                op = r.choice([None] * 6 + ["+", "-", "^"])
                stmts.append(L.Assign(var(m, ty), e, op))
                new = self.known(e, env)
                if op is not None and new is not None:
                    new = None if env[m] is None else L.Binop(ty, op, env[m], new)
                env[m] = new
            elif w < 0.72:
                c, e = self.cond(ty, names), self.step_arith(ty, names)
                stmts.append(L.If(c, L.Block([L.Assign(var(m, ty), e)])))
                parts = [self.known(c, env), self.known(e, env), env[m]]
                env[m] = None if any(x is None for x in parts) else L.IfExpr(
                    ty, parts[0], L.Block([], parts[1]), L.Block([], parts[2]))
            elif w < 0.85:
                value = None if ret is L.UNIT else self.step_arith(ty, names)
                stmts.append(L.If(self.cond(ty, names), L.Block([L.Return(value)])))
                env = {n: None for n in env}  # an early exit: no single closed form
            else:
                t = f"t{i}"
                stmts.append(L.Let(t, ty, var(m, ty)))
                env[t] = env[m]
                names = names + [t]
        tail = None if ret is L.UNIT else self.step_arith(ty, names)
        return [subst(s, now) for s in stmts], subst(tail, now), env

    def mut_ensures(self, prog, h, runs, env, muts, now, was, ret, ty) -> list:
        """One or two clauses over the final values; most are kept only when the samples agree."""
        r = self.rng
        out = []
        want = r.choice([1, 1, 2])
        for _ in range(12):
            if len(out) == want:
                break
            m = r.choice(muts)
            k = r.random()
            seen = [last[h.params[0].name][m] if h.params[0].name == "p" else last[m] for _, last, _ in runs]
            if k < 0.4 and env[m] is not None:
                e = env[m]
                if r.random() < 0.1:
                    e = bop(r.choice(["+", "-"]), e, lit(ty, 1), ty)
                clause = bop("==", now[m], e)
            elif k < 0.65 and seen:
                op = r.choice(["<=", ">=", "<", ">"])
                edge = max(seen) if op in ("<=", "<") else min(seen)
                edge += {"<": 1, ">": -1}.get(op, 0) + r.choice([0] * 8 + [1, -1])
                clause = bop(op, now[m], lit(ty, min(max(edge, 0), ty.hi)))
            elif k < 0.85 or ret is L.UNIT:
                other = r.choice([was[q] for q in muts] + [var("k", ty), now[r.choice(muts)]])
                clause = bop(r.choice(["<=", ">=", "==", "!=", "<", ">"]), now[m], other)
            else:
                clause = bop(r.choice(["<=", ">=", "=="]), rvar(ty), r.choice([now[m], was[m], var("k", ty)]))
            if self.holds_on(prog, h, clause, runs) or r.random() < 0.08:
                out.append(clause)
        return out

    def shape_mut(self) -> Spec:
        """A function `h` that changes its `&mut` arguments and a caller `g` that reads them back:
        `g`'s contract is proved from `h`'s functional model."""
        r = self.rng
        ty = r.choice(UNSIGNED)
        kind = r.choice(["one", "two", "struct", "fields", "through"])
        st = L.StructTy("P", (("x", ty), ("y", ty)))
        muts = ["x"] if kind in ("one", "through") else ["x", "y"]
        ret = ty if r.random() < 0.5 else L.UNIT
        if kind == "struct":
            p = var("p", st)
            now = {n: L.Field(ty, p, n) for n in muts}
            was = {n: L.Field(ty, L.Old(st, p), n) for n in muts}
            params = [L.Param("p", st, "mut"), L.Param("k", ty)]
        else:
            now = {n: L.Deref(ty, n) for n in muts}
            was = {n: L.Old(ty, var(n, ty)) for n in muts}
            params = [L.Param(n, ty, "mut") for n in muts] + [L.Param("k", ty)]
        structs = [st] if kind in ("struct", "fields") else []
        h = L.Fn("h", params, ret, L.Block([]))
        bounds = []  # (name, clause) bounds over the placeholder names
        for n in muts + ["k"]:
            if r.random() < 0.75:
                bounds.append(bop(r.choice(["<=", "<"]), var(n, ty), lit(ty, max(self.const(ty), 1))))
        if len(muts) == 2 and r.random() < 0.2:
            bounds.append(bop(r.choice(["<=", "!="]), var("x", ty), var("y", ty)))
        h.requires = [subst(q, now) for q in bounds]
        stmts, tail, env = self.mut_body(ty, muts, now, was, ret)
        h.body = L.Block(stmts, tail)
        hp = L.Program(structs, [], [h], [])
        runs = self.runs(hp, h)
        h.ensures = self.mut_ensures(hp, h, runs, env, muts, now, was, ret, ty)
        fns, callee = [h], "h"
        if kind == "through":
            # The callee's `&mut` passed on to a second function.
            call = L.Call(ret, "h", [var("x", ty), var("k", ty)])
            body = L.Block([L.ExprStmt(call)]) if ret is L.UNIT else L.Block([], call)
            mid = L.Fn("m", L.clone(params), ret, body, L.clone(h.requires), L.clone(h.ensures))
            fns, callee = [h, mid], "m"

        # `g` passes `a`, `b` and a constant that satisfies the callee's requires.
        ks = [entry["k"] for entry, _, _ in runs]
        key = lit(ty, r.choice(ks) if ks and r.random() < 0.9 else self.const(ty))
        names_of = {"x": var("a", ty), "y": var("b", ty), "k": key}
        a, b = var("a", ty), var("b", ty)
        g = L.Fn("g", [L.Param("a", ty), L.Param("b", ty)], ty, L.Block([]))
        g.requires = [subst(q, names_of) for q in bounds if var_names(q) != {"k"}]
        if r.random() < 0.2:
            g.requires += self.requires_for(g.params, ty)
        body = []
        if structs:
            s = var("s", st)
            body.append(L.Let("s", st, L.StructLit(st, [("x", a), ("y", b)]), True))
            reads = {"u": L.Field(ty, s, "x"), "v": L.Field(ty, s, "y")}
            args = [L.Borrow(st, True, s)]
            if kind == "fields":
                # A field of each of two structs: the C back end refuses two of one struct.
                t = var("t", st)
                body.append(L.Let("t", st, L.StructLit(st, [("x", a), ("y", b)]), True))
                reads["v"] = L.Field(ty, t, "y")
                args = [L.Borrow(ty, True, reads["u"]), L.Borrow(ty, True, reads["v"])]
        else:
            reads = {n: var(n, ty) for n in ["u", "v"][: len(muts)]}
            for name, init in zip(reads, [a, b]):
                body.append(L.Let(name, ty, init, True))
            args = [L.Borrow(ty, True, reads[n]) for n in reads]
        args.append(key)
        names = ["a", "b"]
        for i in range(r.choice([1, 1, 1, 2])):
            call = L.Call(ret, callee, L.clone(args))
            if ret is L.UNIT:
                body.append(L.ExprStmt(call))
            else:
                body.append(L.Let(f"w{i}", ty, call))
                names.append(f"w{i}")
        if r.random() < 0.7:
            tail = var(r.choice(list(reads) + names[2:]), ty)
        else:
            tail = self.step_arith(ty, names + list(reads))
        g.body = L.Block(body, subst(tail, reads))
        prog = L.Program(structs, [], fns + [g], [])
        gruns = self.runs(prog, g)
        for _ in range(12):
            if g.ensures and r.random() < 0.7:
                break
            for q in self.ensures_for(prog, g, None, ty, ["a", "b"]):
                if len(g.ensures) < 2 and (self.holds_on(prog, g, q, gruns) or r.random() < 0.08):
                    g.ensures.append(q)
        return Spec(prog, "g", "mut-" + kind)

    def program(self, witness) -> Spec:
        """A program whose contract mostly holds: `witness(prog)` says whether something fails, and
        three of four failing candidates are replaced by another of the same seed."""
        for attempt in range(8):
            spec = self.candidate()
            if attempt == 7 or witness(spec.prog) is None or self.rng.random() < 0.25:
                return spec
        return spec

    def candidate(self) -> Spec:
        if self.shapes:
            return getattr(self, "shape_" + self.rng.choice(self.shapes))()
        k = self.rng.random()
        if k < 0.45:
            return self.shape_expr()
        if k < 0.65:
            return self.shape_loop()
        if k < 0.8:
            return self.shape_call()
        return self.shape_data()
