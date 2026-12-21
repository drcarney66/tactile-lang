"""The line oracle: every line of the source reaches the binary.

Each line of a program is deleted in turn, and each body expression or statement is changed at one
point. The program that results must be refused, or behave as the reference says the changed
program behaves. Since the unchanged program agrees with the reference too, the binary's behaviour
then changes exactly when the reference's does. A program the reference cannot give a meaning to
(an undefined name, a match that is not exhaustive, a function without its value) must be refused.

The checks in `main` keep the values of the unchanged program, so a change shows as the number of
the first check it breaks.
"""
from __future__ import annotations

import dataclasses
import os
import random
import re

from . import emit
from . import lang as L
from . import verdict
from .build import Toolchain, agrees, run_exe
from .interp import Diverge, Trap, Undefined, expected_values, run_main
from .oracles import Failure
from .static import why_illformed


def _get(root, path):
    for k in path:
        root = root[k] if isinstance(k, int) else getattr(root, k)
    return root


def _walk(node, path, out):
    if isinstance(node, (list, tuple)):
        for i, x in enumerate(node):
            _walk(x, path + (i,), out)
        return
    if not dataclasses.is_dataclass(node) or isinstance(node, (L.Ty, L.Variant)):
        return
    out.append((path, node))
    for f in dataclasses.fields(node):
        if f.name not in ("ty", "enum", "structs", "enums"):
            _walk(getattr(node, f.name), path + (f.name,), out)


def deletions(prog: L.Program):
    """(label, edit) pairs; `edit(q, want)` removes one thing from a copy of the program."""
    nodes: list = []
    _walk(prog, (), nodes)

    def drop(path, attr, i):
        def edit(q, want):
            del getattr(_get(q, path), attr)[i]

        return edit

    def clear(path, attr, value=None):
        def edit(q, want):
            setattr(_get(q, path), attr, value)

        return edit

    def merge_else(path):
        def edit(q, want):
            s = _get(q, path)
            s.then.stmts += s.els.stmts
            s.els = None

        return edit

    def drop_clause(path, attr, i):
        def edit(q, want):
            f = _get(q, path)
            f.named_ret = f.named_ret or bool(f.ensures)
            del getattr(f, attr)[i]

        return edit

    for path, node in nodes:
        if isinstance(node, L.Block):
            for i, s in enumerate(node.stmts):
                yield f"stmt:{type(s).__name__}", drop(path, "stmts", i)
            if node.tail is not None:
                yield "tail", clear(path, "tail")
        elif isinstance(node, L.While):
            for i in range(len(node.invariants)):
                yield "invariant", drop(path, "invariants", i)
            if node.decreases is not None:
                yield "decreases", clear(path, "decreases")
        elif isinstance(node, L.Fn):
            for part in ("requires", "ensures"):
                for i in range(len(getattr(node, part))):
                    yield part, drop_clause(path, part, i)
        elif isinstance(node, L.Match):
            for i in range(len(node.arms)):
                yield "arm", drop(path, "arms", i)
        elif isinstance(node, (L.If, L.IfLet)):
            if node.els is not None and node.then.tail is None:
                yield "else", merge_else(path)
        elif isinstance(node, L.Check) and node.negate:
            yield "negated-check", clear(path, "negate", False)
            yield "positive-check", clear(path, "positive", False)

    def drop_check(k):
        def edit(q, want):
            del q.checks[k]
            del want[k]

        return edit

    def drop_decl(attr, k):
        def edit(q, want):
            del getattr(q, attr)[k]

        return edit

    for k in range(len(prog.checks)):
        yield "check", drop_check(k)
    for attr in ("structs", "enums"):
        for k in range(len(getattr(prog, attr))):
            yield attr[:-1], drop_decl(attr, k)


def numbered(prog: L.Program) -> L.Program:
    """A copy whose checks keep their exit codes when one of them is deleted."""
    q = L.clone(prog)
    for k, chk in enumerate(q.checks):
        chk.code = (k % 250) + 1
    return q


class Run:
    """One compiler and one directory, with the statistics and failures of a program."""

    def __init__(self, tc: Toolchain, workdir: str, backend: str = "x86"):
        self.tc = tc
        self.workdir = workdir
        self.backend = backend
        self.stats: dict = {}
        self.fails: list = []

    def bump(self, k, n=1):
        self.stats[k] = self.stats.get(k, 0) + n

    def note(self, k, message):
        self.stats.setdefault(k, []).append(message)

    def compile(self, source: str):
        os.makedirs(self.workdir, exist_ok=True)
        src = os.path.join(self.workdir, "l.tl")
        with open(src, "w") as f:
            f.write(source)
        if self.backend == "x86":
            exe = os.path.join(self.workdir, "l.x86")
            return self.tc.compile_x86(src, exe), exe
        return self.tc.compile_c(src, os.path.join(self.workdir, "lc"), "-O1")

    def reference(self, q, want):
        """The outcome of `q` against the expected values, or None if it has none."""
        try:
            return run_main(q, want, "checked" if self.backend == "x86" else "wrap", fuel=50000)
        except (Diverge, Undefined, RecursionError):
            return None

    def fail(self, kind, message, q, source, expected=None, got=None, oracle="lines"):
        self.fails.append(Failure(oracle, self.backend, kind, message, prog=q, source=source,
                                  expected=expected, got=got))

    def judge(self, what: str, q, want, source: str, label: str):
        """`source` is the text of the changed program `q`."""
        why = why_illformed(q)
        r, exe = self.compile(source)
        if r.status == "refused":
            if why:
                self.bump(f"{what}:refused-as-it-must")
            else:
                self.bump(f"{what}:refused")
                self.note(f"{what}:refusals", r.message)
            return
        if r.status != "ok":
            self.fail("compiler-" + r.status, f"{label}: {r.message}", q, source)
            return
        if why:
            self.fail("accepted-illformed", f"{label}: {why}", q, source)
            self.fails[-1].reason = re.sub(r"(name|function|field|struct|enum) \S+", r"\1 X", why)
            return
        ref = self.reference(q, want)
        if ref is None:
            self.bump(f"{what}:skipped-no-outcome")
            return
        got = run_exe(exe, 5.0)
        self.bump(f"{what}:run")
        if not agrees(ref, got):
            # A plain execution failure of the changed program, so that the shrinker takes it.
            self.fail("mismatch", f"{label}: reference {ref}, binary {got}", q, source, ref, got, oracle="exec")


def check_program(prog: L.Program, tc: Toolchain, workdir: str, backend="x86", n_mutants=40,
                  rng: random.Random | None = None, header: str = "", deletions_too=True) -> tuple:
    rng = rng or random.Random(0)
    run = Run(tc, workdir, backend)
    prog = numbered(prog)
    try:
        want = expected_values(prog)
    except Diverge:
        run.bump("skipped:diverges")
        return run.stats, run.fails
    source = emit.program(prog, want, header)
    base = run.reference(prog, want)
    r, exe = run.compile(source)
    if r.status != "ok" or base is None:
        run.bump("skipped:" + ("refused" if r.status == "refused" else r.status if r.status != "ok" else "undefined"))
        return run.stats, run.fails
    if not agrees(base, run_exe(exe, 5.0)):
        run.bump("skipped:base-mismatch")
        run.fail("mismatch", f"unchanged program: reference {base}", prog, source, base, None, oracle="exec")
        return run.stats, run.fails
    run.bump("programs")

    if deletions_too:
        by_text = {}
        for label, edit in deletions(prog):
            q, wq = L.clone(prog), list(want)
            edit(q, wq)
            try:
                text = emit.program(q, wq, header)
            except (ValueError, KeyError, IndexError):
                continue
            by_text.setdefault(text, (label, q, wq))
        lines = source.split("\n")[:-1]
        for i, line in enumerate(lines):
            deleted = "\n".join(lines[:i] + lines[i + 1:]) + "\n"
            run.bump("lines")
            entry = by_text.get(deleted)
            if entry is not None:
                label, q, wq = entry
                run.judge("delete", q, wq, deleted, f"line {i + 1} ({label}) deleted: {line.strip()[:60]}")
                continue
            # No tree for this text: a brace, a header, the import or a comment.
            r, exe = run.compile(deleted)
            if r.status == "refused":
                run.bump("delete-syntax:refused")
                continue
            if r.status != "ok":
                run.fail("compiler-" + r.status, f"line {i + 1} deleted: {r.message}", prog, deleted)
                continue
            text = line.strip()
            got = run_exe(exe, 5.0)
            if not agrees(base, got):
                run.fail("accepted-deletion-changes", f"line {i + 1} `{text[:80]}` deleted: was {base}, now {got}",
                         prog, deleted, base, got)
            elif text and not text.startswith("//") and not text.startswith("use "):
                run.fail("accepted-deletion", f"line {i + 1} `{text[:80]}` deleted and the program still builds",
                         prog, deleted)
            else:
                run.bump("delete-syntax:no-effect")

    sites = verdict.sites(L.clone(prog))
    body = [i for i, (label, _) in enumerate(sites) if label.split(":")[0] in ("body", "delete", "reorder")]
    for i in rng.sample(body, min(len(body), n_mutants)):
        q, label = verdict.mutant(prog, i)
        try:
            text = emit.program(q, want, header)
        except (ValueError, KeyError, IndexError):
            continue
        run.bump("mutants")
        run.judge("mutate", q, want, text, f"site {i} ({label})")
    return run.stats, run.fails
