"""Shrinks a failing program while the failure stays.

Replacements keep types, and a candidate that the reference cannot evaluate (a variable that is
no longer defined) is rejected, so what is left is a program that still means something.
"""
from __future__ import annotations

import copy
import dataclasses

from . import lang as L


def _get(root, path):
    for k in path:
        root = root[k] if isinstance(k, int) else getattr(root, k)
    return root


def _set(root, path, value):
    parent = _get(root, path[:-1])
    k = path[-1]
    if isinstance(parent, tuple):
        new = list(parent)
        new[k] = value
        _set(root, path[:-1], tuple(new))
    elif isinstance(k, int):
        parent[k] = value
    else:
        setattr(parent, k, value)


def _walk(node, path, out):
    if isinstance(node, (list, tuple)):
        for i, x in enumerate(node):
            _walk(x, path + (i,), out)
        return
    if not dataclasses.is_dataclass(node) or isinstance(node, (L.Ty, L.Variant)):
        return
    out.append((path, node))
    for f in dataclasses.fields(node):
        if f.name in ("ty", "enum", "structs", "enums"):
            continue
        _walk(getattr(node, f.name), path + (f.name,), out)


def positions(prog) -> list:
    out: list = []
    _walk(prog, (), out)
    return out


def _children(e) -> list:
    """Direct sub-expressions of `e`, for hoisting."""
    out: list = []
    for f in dataclasses.fields(e):
        if f.name == "ty":
            continue
        v = getattr(e, f.name)
        if isinstance(v, L.Expr):
            out.append(v)
        elif isinstance(v, L.Block) and not v.stmts and v.tail is not None:
            out.append(v.tail)
        elif isinstance(v, list):
            for x in v:
                if isinstance(x, L.Expr):
                    out.append(x)
                elif isinstance(x, tuple):
                    for y in x:
                        if isinstance(y, L.Expr):
                            out.append(y)
                        elif isinstance(y, L.Block) and not y.stmts and y.tail is not None:
                            out.append(y.tail)
    return out


def _trivial(ty):
    if isinstance(ty, L.IntTy):
        return [L.Lit(ty, 0), L.Lit(ty, 1)] + ([L.Lit(ty, -1)] if ty.signed else [L.Lit(ty, ty.hi)])
    if isinstance(ty, L.BoolTy):
        return [L.Lit(ty, True), L.Lit(ty, False)]
    return []


def candidates(prog):
    """(description, edit) pairs; an edit changes a copy of the program in place."""
    # Fewer checks.
    n = len(prog.checks)
    if n > 1:
        yield "first half", lambda p: p.checks.__delitem__(slice(n // 2, None))
        yield "second half", lambda p: p.checks.__delitem__(slice(0, n // 2))
    for i in range(n):
        if n > 1:
            yield f"check {i}", lambda p, i=i: p.checks.__delitem__(i)
    # Unused functions and declarations.
    used = set()
    for path, node in positions(prog):
        if isinstance(node, L.Call):
            used.add(node.fn)
    for i, f in enumerate(prog.fns):
        if f.name not in used:
            yield f"fn {f.name}", lambda p, i=i: p.fns.__delitem__(i)
    pos = positions(prog)
    # Statements.
    for path, node in pos:
        if isinstance(node, L.Block):
            for i in reversed(range(len(node.stmts))):
                yield "stmt", lambda p, path=path, i=i: _get(p, path).stmts.__delitem__(i)
            for i, s in enumerate(node.stmts):
                if isinstance(s, (L.If, L.IfLet)):
                    for part in ("then", "els"):
                        b = getattr(s, part)
                        if b is not None:
                            yield "unwrap", lambda p, path=path, i=i, b=b: _get(p, path).stmts.__setitem__(
                                slice(i, i + 1), copy.deepcopy(b.stmts))
                elif isinstance(s, (L.While, L.For, L.Loop)):
                    yield "unloop", lambda p, path=path, i=i, b=s.body: _get(p, path).stmts.__setitem__(
                        slice(i, i + 1), copy.deepcopy(b.stmts))
    # Contract clauses, effects.
    for path, node in pos:
        if isinstance(node, L.Fn):
            for part in ("requires", "ensures"):
                for i in range(len(getattr(node, part))):
                    yield part, lambda p, path=path, part=part, i=i: getattr(_get(p, path), part).__delitem__(i)
        if isinstance(node, L.While):
            for i in range(len(node.invariants)):
                yield "inv", lambda p, path=path, i=i: _get(p, path).invariants.__delitem__(i)
    # Expressions: hoist a child of the same type, or replace with a small literal.
    exprs = [(path, node) for path, node in pos if isinstance(node, L.Expr) and path]
    exprs.sort(key=lambda x: len(x[0]))
    for path, node in exprs:
        if isinstance(node, L.Lit):
            if isinstance(node.ty, L.IntTy) and node.value not in (0, 1):
                for v in (0, 1, -1, node.value // 2, node.value - 1 if node.value > 0 else node.value + 1):
                    if node.ty.fits(v) and abs(v) < abs(node.value):
                        yield "lit", lambda p, path=path, v=v: setattr(_get(p, path), "value", v)
            # A plain `-128i8` is its own (known) case: never introduce one while shrinking.
            if node.style != "dec" and not (isinstance(node.ty, L.IntTy) and node.ty.signed
                                            and node.value == node.ty.lo):
                yield "style", lambda p, path=path: setattr(_get(p, path), "style", "dec")
            continue
        for c in _children(node):
            if c.ty == node.ty:
                yield "hoist", lambda p, path=path, c=c: _set(p, path, copy.deepcopy(c))
        if isinstance(node, (L.Var, L.Deref)):
            continue
        for t in _trivial(node.ty):
            yield "trivial", lambda p, path=path, t=t: _set(p, path, copy.deepcopy(t))


def size(prog) -> int:
    return len(positions(prog))


def shrink(prog, still_fails, max_tries: int = 4000):
    """The smallest program found by greedy edits for which `still_fails` holds."""
    best = prog
    tries = 0
    improved = True
    while improved and tries < max_tries:
        improved = False
        for name, edit in candidates(best):
            if tries >= max_tries:
                break
            cand = copy.deepcopy(best)
            try:
                edit(cand)
            except (IndexError, AttributeError, KeyError):
                continue
            tries += 1
            try:
                ok = still_fails(cand)
            except Exception:  # an ill-formed candidate
                ok = False
            if ok:
                best = cand
                improved = True
                break
    return best
