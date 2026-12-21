"""The verdict oracle: `verdict=pass` must mean that no input breaks anything.

For a program with contracts the reference interpreter looks for a witness: inputs satisfying a
function's requires on which an ensures, invariant, assert, decreases, callee requires or trap
condition fails. A witness and `verdict=pass` together are a soundness failure. A `refuted`
verdict on a program without any witness among all its inputs is one too.

Every passing program is then mutated one point at a time: each clause, operation, literal and
statement. A mutant with a witness must not pass, and the report must name the function that
changed or one that calls it.
"""
from __future__ import annotations

import os
import random
import re

from . import emit
from . import lang as L
from .contracts import ContractGen, exhaustive_inputs, judge, sample_inputs


class Failure:
    def __init__(self, oracle, backend, kind, message, seed=None, level=None, prog=None, source="",
                 expected=None, got=None, label=""):
        self.oracle = oracle
        self.backend = backend
        self.kind = kind
        self.message = message
        self.seed = seed
        self.level = level
        self.prog = prog
        self.source = source
        self.expected = expected
        self.got = got
        self.label = label

    def signature(self):
        head = self.label.split(":")[0] if self.label else "base"
        return (self.oracle, self.backend, self.kind, head)


# ---- mutation ------------------------------------------------------------------------------------

SWAPS = {
    "+": ["-", "*"], "-": ["+"], "*": ["+"], "/": ["%"], "%": ["/"],
    "<": ["<=", ">"], "<=": ["<", ">="], ">": [">=", "<"], ">=": [">", "<="],
    "==": ["!="], "!=": ["=="], "&": ["|"], "|": ["&", "^"], "^": ["|"],
    ">>": ["<<"], "<<": [">>"], "&&": ["||"], "||": ["&&"], "==>": ["&&"],
}


def expr_variants(e, params):
    """Small changes to one expression node."""
    out = []
    if isinstance(e, L.Lit) and isinstance(e.ty, L.IntTy):
        for v in (e.value + 1, e.value - 1, 0, e.ty.hi):
            if v != e.value and e.ty.fits(v):
                out.append(("lit", L.Lit(e.ty, v)))
    elif isinstance(e, L.Binop):
        for op in SWAPS.get(e.op, []):
            if op in ("<<", ">>") or e.op in ("<<", ">>"):
                if e.rhs.ty != L.U32:
                    continue
            out.append(("op", L.Binop(e.ty, op, e.lhs, e.rhs)))
        if e.lhs.ty == e.rhs.ty and e.op in ("-", "/", "%", "<", "<=", ">", ">=", "==>"):
            out.append(("swap", L.Binop(e.ty, e.op, e.rhs, e.lhs)))
        if e.lhs.ty == e.ty:
            out.append(("drop", e.lhs))
    elif isinstance(e, L.Var):
        for p in params:
            if p.name != e.name and p.ty == e.ty:
                out.append(("var", L.Var(e.ty, p.name)))
    elif isinstance(e, L.Deref):
        for p in params:
            if p.name != e.name and p.ty == e.ty and p.mode == "mut":
                out.append(("var", L.Deref(e.ty, p.name)))
    elif isinstance(e, L.Method):
        for m in ("wrapping_add", "wrapping_sub", "wrapping_mul"):
            if m != e.method:
                out.append(("method", L.Method(e.ty, m, e.recv, e.args)))
    elif isinstance(e, L.IfExpr):
        out.append(("branch", L.IfExpr(e.ty, e.cond, e.els, e.then)))
    return out


def sites(prog: L.Program) -> list:
    """Every point of the program that can be changed, as (label, apply) where apply mutates
    `prog` in place. The order depends only on the shape of the tree."""
    out: list = []

    def expr_sites(fn, where, holder, key, params):
        e = holder[key] if isinstance(holder, list) else getattr(holder, key)

        def setter(new, holder=holder, key=key):
            if isinstance(holder, list):
                holder[key] = new
            else:
                setattr(holder, key, new)

        for tag, new in expr_variants(e, params):
            out.append((f"{where}:{fn.name}:{tag}", lambda new=new, setter=setter: setter(new)))
        if isinstance(e, (L.Lit, L.Var, L.ResultVar)):
            return
        if isinstance(e, L.Binop):
            expr_sites(fn, where, e, "lhs", params)
            expr_sites(fn, where, e, "rhs", params)
        elif isinstance(e, (L.Unop, L.Conv, L.Old)):
            expr_sites(fn, where, e, "arg", params)
        elif isinstance(e, L.Method):
            expr_sites(fn, where, e, "recv", params)
            for i in range(len(e.args)):
                expr_sites(fn, where, e.args, i, params)
        elif isinstance(e, L.IfExpr):
            expr_sites(fn, where, e, "cond", params)
            block_sites(fn, where, e.then, params)
            block_sites(fn, where, e.els, params)
        elif isinstance(e, L.Call):
            for i in range(len(e.args)):
                expr_sites(fn, where, e.args, i, params)
        elif isinstance(e, (L.Field, L.TupleIdx)):
            expr_sites(fn, where, e, "base", params)
        elif isinstance(e, L.Index):
            expr_sites(fn, where, e, "base", params)
            expr_sites(fn, where, e, "index", params)
        elif isinstance(e, (L.TupleLit, L.ArrayLit)):
            for i in range(len(e.elems)):
                expr_sites(fn, where, e.elems, i, params)
        elif isinstance(e, L.ArrayRep):
            expr_sites(fn, where, e, "elem", params)
        elif isinstance(e, L.StructLit):
            for i in range(len(e.fields)):
                name, _ = e.fields[i]

                class Slot:
                    pass

                slot = Slot()
                slot.value = e.fields[i][1]
                before = len(out)
                expr_sites(fn, where, slot, "value", params)

                def wrap(apply, slot=slot, lst=e.fields, i=i, name=name):
                    def go():
                        apply()
                        lst[i] = (name, slot.value)

                    return go

                out[before:] = [(label, wrap(apply)) for label, apply in out[before:]]
        elif isinstance(e, L.Match):
            expr_sites(fn, where, e, "scrut", params)
            for _, _, body in e.arms:
                block_sites(fn, where, body, params)

    def stmt_sites(fn, where, stmts, i, params):
        s = stmts[i]
        if isinstance(s, (L.Assign, L.Assert, L.If, L.ExprStmt, L.While, L.Return, L.Break)):
            out.append((f"delete:{fn.name}:{type(s).__name__}", lambda stmts=stmts, i=i: stmts.pop(i)))
        if i + 1 < len(stmts) and not isinstance(s, (L.Let, L.LetPat)) and not isinstance(stmts[i + 1], (L.Let, L.LetPat)):
            def swap(stmts=stmts, i=i):
                stmts[i], stmts[i + 1] = stmts[i + 1], stmts[i]

            out.append((f"reorder:{fn.name}", swap))
        if isinstance(s, L.Let):
            expr_sites(fn, where, s, "value", params)
        elif isinstance(s, L.LetPat):
            expr_sites(fn, where, s, "value", params)
        elif isinstance(s, L.Assign):
            expr_sites(fn, where, s, "place", params)
            expr_sites(fn, where, s, "value", params)
        elif isinstance(s, L.Assert):
            expr_sites(fn, "assert", s, "cond", params)
        elif isinstance(s, L.If):
            expr_sites(fn, where, s, "cond", params)
            block_sites(fn, where, s.then, params)
            if s.els is not None:
                block_sites(fn, where, s.els, params)
        elif isinstance(s, L.While):
            expr_sites(fn, where, s, "cond", params)
            for k in range(len(s.invariants)):
                out.append((f"invariant:{fn.name}:drop", lambda s=s, k=k: s.invariants.pop(k)))
                expr_sites(fn, "invariant", s.invariants, k, params)
            if s.decreases is not None:
                expr_sites(fn, "decreases", s, "decreases", params)
            block_sites(fn, where, s.body, params)
        elif isinstance(s, L.Return) and s.value is not None:
            expr_sites(fn, where, s, "value", params)
        elif isinstance(s, L.ExprStmt):
            expr_sites(fn, where, s, "expr", params)

    def block_sites(fn, where, b, params):
        for i in range(len(b.stmts)):
            stmt_sites(fn, where, b.stmts, i, params)
        if b.tail is not None:
            expr_sites(fn, where, b, "tail", params)

    for fn in prog.fns:
        for k in range(len(fn.requires)):
            out.append((f"requires:{fn.name}:drop", lambda fn=fn, k=k: fn.requires.pop(k)))
            expr_sites(fn, "requires", fn.requires, k, fn.params)
        for k in range(len(fn.ensures)):
            def negate(fn=fn, k=k):
                fn.ensures[k] = L.Unop(L.BOOL, "!", fn.ensures[k])

            out.append((f"ensures:{fn.name}:not", negate))
            expr_sites(fn, "ensures", fn.ensures, k, fn.params)
        block_sites(fn, "body", fn.body, fn.params)
    return out


def mutant(prog: L.Program, index: int):
    """A copy of `prog` changed at site `index`, with the site's label."""
    q = L.clone(prog)
    label, apply = sites(q)[index]
    apply()
    return q, label


def callers_of(prog: L.Program, name: str) -> set:
    """`name` and every function that reaches it."""
    calls: dict = {}

    def walk(x, acc):
        if isinstance(x, L.Call):
            acc.add(x.fn)
        if isinstance(x, (L.Ty, str, int, bool)) or x is None:
            return
        if isinstance(x, (list, tuple)):
            for y in x:
                walk(y, acc)
            return
        if hasattr(x, "__dataclass_fields__"):
            for f in x.__dataclass_fields__:
                if f != "ty":
                    walk(getattr(x, f), acc)

    for fn in prog.fns:
        acc: set = set()
        walk(fn.body, acc)
        calls[fn.name] = acc
    out = {name}
    changed = True
    while changed:
        changed = False
        for f, cs in calls.items():
            if f not in out and cs & out:
                out.add(f)
                changed = True
    return out


# ---- judging -------------------------------------------------------------------------------------

def witness(prog: L.Program, rng) -> tuple | None:
    """(function, args, kind, detail) for the first function whose contract fails."""
    for fn in prog.fns:
        w, _ = judge(prog, fn, sample_inputs(prog, fn, rng))
        if w is not None:
            return (fn.name, w[0], w[1], w[2])
    return None


def exhaustive_witness(prog: L.Program):
    """Like `witness` over every input; None for unknown, False for none."""
    for fn in prog.fns:
        inputs = exhaustive_inputs(fn)
        if inputs is None:
            return None
        w, _ = judge(prog, fn, inputs)
        if w is not None:
            return (fn.name, w[0], w[1], w[2])
    return False


def source_of(prog: L.Program, header: str) -> str:
    return emit.program(prog, [], header)


def prove(prog, tc, workdir, header="") -> tuple:
    src = source_of(prog, header)
    path = os.path.join(workdir, "v.tl")
    with open(path, "w") as f:
        f.write(src)
    return tc.prove(path), src


def names_in(detail: str) -> set:
    return set(re.findall(r"`([A-Za-z_][A-Za-z0-9_]*?)(?:_safe[a-z0-9_]*|\.[a-z]+)?`", detail)) | set(
        re.findall(r"^([A-Za-z_][A-Za-z0-9_]*)\.", detail))


def judge_case(prog, tc, workdir, rng, header, label, stats, fails, changed: str | None):
    def bump(k):
        stats[k] = stats.get(k, 0) + 1

    kind = label.split(":")[0] if label else "base"
    w = witness(prog, rng)
    v, src = prove(prog, tc, workdir, header)
    bump(f"{kind}:{'false' if w else 'true'}:{v.verdict}")
    backend = "prover"
    if v.verdict == "pass":
        if w is not None:
            fails.append(Failure("verdict", backend, "false-pass",
                                 f"pass, but {w[0]}{tuple(w[1])} breaks {w[2]} {w[3]}",
                                 prog=prog, source=src, label=label))
        return v, w
    if v.verdict == "refuted" and w is None:
        all_w = exhaustive_witness(prog)
        if all_w is False:
            fails.append(Failure("verdict", backend, "false-refutation",
                                 f"refuted ({v.detail}), but no input breaks anything",
                                 prog=prog, source=src, label=label))
        else:
            bump("refuted:unconfirmed" if all_w is None else "refuted:confirmed-exhaustively")
    if v.verdict in ("parse_err", "check_err"):
        bump("rejected:" + v.verdict)
    if w is not None and changed is not None and v.verdict in ("refuted", "unproved"):
        named = names_in(v.detail)
        if named and not (named & callers_of(prog, changed)):
            fails.append(Failure("verdict", backend, "misattributed",
                                 f"changed {changed}; report names {sorted(named)}: {v.detail}",
                                 prog=prog, source=src, label=label))
        elif not named:
            bump("unnamed:" + v.detail[:60])
    return v, w


def check_seed(seed: int, tc, workdir: str, n_mutants: int = 12, shapes: tuple | None = None) -> tuple:
    stats: dict = {}
    fails: list = []
    rng = random.Random(seed)
    spec = ContractGen(seed, shapes).program(lambda p: witness(p, random.Random(seed)))
    prog = spec.prog
    v, w = judge_case(prog, tc, workdir, rng, f"seed={seed} shape={spec.shape}", "", stats, fails, None)
    stats["programs"] = stats.get("programs", 0) + 1
    stats[f"shape:{spec.shape}:{v.verdict}"] = stats.get(f"shape:{spec.shape}:{v.verdict}", 0) + 1
    if v.verdict != "pass" or w is not None:
        return stats, fails
    n = len(sites(prog))
    for i in rng.sample(range(n), min(n, n_mutants)):
        q, label = mutant(prog, i)
        changed = label.split(":")[1]
        judge_case(q, tc, workdir, rng, f"seed={seed} shape={spec.shape} mutant={i} {label}", label, stats,
                   fails, changed)
        stats["mutants"] = stats.get("mutants", 0) + 1
    for f in fails:
        f.seed, f.level = seed, spec.shape
    return stats, fails
