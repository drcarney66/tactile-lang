"""The execution oracle: the built program does what the reference does."""
from __future__ import annotations

import os
import traceback

from . import emit
from . import lang as L
from .build import Toolchain, agrees, normalize, run_exe
from .interp import Diverge, Undefined, expected_values, run_main


class Failure:
    reason = ""  # what failures group by, when the message names one program's text

    def __init__(self, oracle, backend, kind, message, seed=None, level=None, prog=None, source="",
                 expected=None, got=None):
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

    def signature(self):
        if self.kind in ("mismatch", "false-pass"):
            return (self.oracle, self.backend, self.kind)
        return (self.oracle, self.backend, self.kind, normalize(self.reason or self.message))


def prepare(prog: L.Program, header: str = "") -> tuple:
    """(source, expected values, outcome by the checked reference). Raises Diverge."""
    want = expected_values(prog)
    outcome = run_main(prog, want, "checked")
    return emit.program(prog, want, header), want, outcome


def shape(expected, got):
    """The kind of disagreement, kept while shrinking: exit/exit, exit/signal, trap/exit, ..."""
    return (expected[0] if expected else None, got[0] if got else None)


def shrink_failure(f: Failure, tc: Toolchain, workdir: str, max_tries: int = 3000) -> Failure:
    """The same kind of failure on the smallest program the shrinker finds."""
    from . import shrink

    if f.oracle != "exec" or f.prog is None or f.backend not in ("x86", "c"):
        return f
    want_shape = shape(f.expected, f.got)

    def still(p):
        _, fails = exec_check(p, tc, workdir, (f.backend,))
        return any(g.signature() == f.signature() and shape(g.expected, g.got) == want_shape
                   for g in fails)

    small = shrink.shrink(f.prog, still, max_tries)
    _, fails = exec_check(small, tc, workdir, (f.backend,))
    for g in fails:
        if g.signature() == f.signature() and shape(g.expected, g.got) == want_shape:
            g.seed, g.level = f.seed, f.level
            return g
    return f


def exec_check(prog: L.Program, tc: Toolchain, workdir: str, backends=("x86", "c"), header="",
               c_opt="-O2") -> tuple:
    """Returns (stats: dict, failures: list)."""
    stats: dict = {}
    fails: list = []

    def bump(k):
        stats[k] = stats.get(k, 0) + 1

    try:
        source, want, outcome = prepare(prog, header)
    except Diverge:
        bump("skipped:diverges")
        return stats, fails
    bump("programs")
    if outcome[0] == "trap":
        bump("programs:trapping")
    elif outcome[1] != 0:
        fails.append(Failure("exec", "reference", "generator",
                             f"checked reference exits {outcome[1]} on its own expected values",
                             prog=prog, source=source))
        return stats, fails
    os.makedirs(workdir, exist_ok=True)
    src = os.path.join(workdir, "p.tl")
    with open(src, "w") as f:
        f.write(source)
    if "x86" in backends:
        exe = os.path.join(workdir, "p.x86")
        r = tc.compile_x86(src, exe)
        if r.status == "refused":
            bump("x86:refused")
            stats.setdefault("x86:refusals", []).append(r.message)
        elif r.status != "ok":
            fails.append(Failure("exec", "x86", "compiler-" + r.status, r.message, prog=prog, source=source))
        else:
            got = run_exe(exe)
            bump("x86:run")
            if not agrees(outcome, got):
                fails.append(Failure("exec", "x86", "mismatch", f"reference {outcome}, binary {got}",
                                     prog=prog, source=source, expected=outcome, got=got))
    if "c" in backends:
        r, exe = tc.compile_c(src, os.path.join(workdir, "c"), c_opt)
        if r.status == "refused":
            bump("c:refused")
            stats.setdefault("c:refusals", []).append(r.message)
        elif r.status != "ok":
            fails.append(Failure("exec", "c", "compiler-" + r.status, r.message, prog=prog, source=source))
        else:
            try:
                expect_c = run_main(prog, want, "wrap")
            except (Undefined, Diverge):
                bump("c:skipped-undefined")
                return stats, fails
            got = run_exe(exe)
            bump("c:run")
            if not agrees(expect_c, got):
                fails.append(Failure("exec", "c", "mismatch", f"reference {expect_c}, binary {got}",
                                     prog=prog, source=source, expected=expect_c, got=got))
    return stats, fails
