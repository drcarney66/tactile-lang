"""Differential fuzzing of the three proof kernels on the same declaration streams.

Seeds: random Lean declarations (gen.py) elaborated by Lean and exported as unit streams, plus
direct universe-level declarations with a known answer. Every seed is checked by tlc's internal
kernel, Lean (tl_replay) and nanoda; accepted seeds are then mutated (mutate.py) and re-checked.

Finding classes:
  DISAGREE        tlc and Lean answer differently
  NANODA          nanoda differs from tlc and Lean
  CRASH           a kernel crashed, hung or produced no verdict
  SEED-REFUSED    a kernel refused a declaration Lean's elaborator accepted
  BAD-ACCEPTED    a kernel accepted a non-positive inductive or a wrong universe claim (critical)
  LEVEL-MISSED    a kernel refused a true universe-level equality (incompleteness)
Differences with a known, checked explanation (see tools/fuzz-kernel/FINDINGS.md):
  LEAN-INCOMPLETE Lean refuses a mutant that equals its accepted seed modulo level equivalence
  NANODA-LENIENT  nanoda accepts a mutant that differs from its seed only where it means nothing
  NANODA-STRICT   nanoda refuses a mutant that equals its seed modulo binder info and levels
"""

import json
import os
import random
from concurrent.futures import ThreadPoolExecutor

import common
import gen
import level
import mutate
import ndjson
import kernels


def build_exporter(work):
    d = os.path.join(work, "lean")
    os.makedirs(d, exist_ok=True)
    common.must(["lean", "-j1", "-o", os.path.join(d, "FuzzExport.olean"), "FuzzExport.lean"], cwd=common.HERE,
                timeout=900)
    names = os.path.join(d, "base.txt")
    base = ndjson.Base(common.BASE)
    with open(names, "w", encoding="utf-8") as f:
        f.write("".join(ndjson.dotted(n) + "\n" for n in base.constants))
    return d, names


def lean_seeds(work, exporter, names, seed, count=40, negatives=4):
    """Elaborates one random program; returns [(tag, decls, expect_accept, roots)]."""
    src, groups = gen.seeded(seed, count, negatives)
    d = os.path.join(work, "lean", f"p{seed}")
    out = os.path.join(d, "out")
    os.makedirs(out, exist_ok=True)
    lit = ", ".join("({}, [{}])".format("true" if force else "false", ", ".join("`" + x for x in roots))
                    for force, roots, _ in groups)
    path = os.path.join(d, "Prog.lean")
    with open(path, "w", encoding="utf-8") as f:
        f.write(src + f'\n#eval FuzzExport.exportUnits "{out}" "{names}" [{lit}]\n')
    env = dict(os.environ, LEAN_PATH=exporter)
    rc, log = common.run(["lean", "-j1", path], timeout=600, env=env)
    seeds = []
    for k, (_, roots, expect) in enumerate(groups):
        p = os.path.join(out, f"{k}.ndjson")
        if os.path.exists(p):
            with open(p, encoding="utf-8") as f:
                decls, _ = ndjson.parse(f.read())
            seeds.append((f"p{seed}.{k}", decls, expect, roots))
    if not seeds:
        raise RuntimeError(f"no declaration was exported (rc={rc}): {log[-2000:]}")
    return seeds


# ---- universe levels with a known answer ----------------------------------------------------------

def rand_level(r, depth, params):
    if depth <= 0 or r.random() < 0.25:
        k = r.randrange(len(params) + 1)
        return ('zero',) if k == len(params) else ('param', params[k])
    op = r.choice(['succ', 'max', 'imax', 'imax'])
    if op == 'succ':
        return ('succ', rand_level(r, depth - 1, params))
    return (op, rand_level(r, depth - 1, params), rand_level(r, depth - 1, params))


def level_value(lv, sigma):
    k = lv[0]
    if k == 'zero':
        return 0
    if k == 'succ':
        return level_value(lv[1], sigma) + 1
    if k == 'max':
        return max(level_value(lv[1], sigma), level_value(lv[2], sigma))
    if k == 'imax':
        b = level_value(lv[2], sigma)
        return 0 if b == 0 else max(level_value(lv[1], sigma), b)
    return sigma[lv[1]]


PARAMS = [("u",), ("v",), ("w",)]
SIGMAS = [dict(zip(PARAMS, p)) for p in level.POINTS]


def levels_equal(a, b):
    return all(level_value(a, s) == level_value(b, s) for s in SIGMAS)


def rewrite_level(r, lv):
    """A level that is often, but not always, equal to lv."""
    k = lv[0]
    choice = r.randrange(9)
    if choice == 0 and k in ('max', 'imax'):
        return (k, lv[2], lv[1])
    if choice == 1:
        return ('max', lv, lv)
    if choice == 2 and k == 'imax':
        return ('max', lv[1], lv[2])
    if choice == 3 and k == 'imax' and lv[2][0] == 'imax':
        return ('max', ('imax', lv[1], lv[2][2]), lv[2])
    if choice == 4 and k == 'imax' and lv[2][0] == 'max':
        return ('max', ('imax', lv[1], lv[2][1]), ('imax', lv[1], lv[2][2]))
    if choice == 5 and k == 'succ' and lv[1][0] == 'max':
        return ('max', ('succ', lv[1][1]), ('succ', lv[1][2]))
    if choice == 6:
        return ('max', lv, rand_level(r, 1, PARAMS))
    if choice == 7 and k in ('max', 'imax', 'succ'):
        return (k,) + tuple(rewrite_level(r, x) for x in lv[1:])
    if choice == 8:
        return ('imax', lv, rand_level(r, 2, PARAMS))
    return lv


def level_case(r, k):
    """One unit whose acceptance is exactly the equality of two random levels."""
    a = rand_level(r, r.choice([1, 2, 3, 4]), PARAMS)
    b = rewrite_level(r, rewrite_level(r, a)) if r.random() < 0.75 else rand_level(r, 3, PARAMS)
    shape = r.randrange(3)
    name = ("lvl", k)
    if shape == 0:  # def t : Sort (a+1) := Sort b
        decls = [{"tag": "def", "name": name, "levelParams": PARAMS, "type": ('sort', ('succ', a)),
                  "value": ('sort', b), "hints": "abbrev", "safety": "safe", "all": [name]}]
    elif shape == 1:  # g.{u} : Sort (u+1) := Sort u ; t : Sort (b+1) := g.{a}
        g = ("g", k)
        u = ('param', ("x",))
        decls = [{"tag": "def", "name": g, "levelParams": [("x",)], "type": ('sort', ('succ', u)),
                  "value": ('sort', u), "hints": "abbrev", "safety": "safe", "all": [g]},
                 {"tag": "def", "name": name, "levelParams": PARAMS, "type": ('sort', ('succ', b)),
                  "value": ('const', g, (a,)), "hints": "abbrev", "safety": "safe", "all": [name]}]
    else:  # (A : Sort a) -> (B : Sort a') : the type of a Pi is imax
        x = rand_level(r, 2, PARAMS)
        pi = ('pi', ("x",), ('sort', x), ('sort', a), "default")
        want = ('imax', ('succ', x), ('succ', a))
        b = rewrite_level(r, want) if r.random() < 0.75 else rand_level(r, 3, PARAMS)
        a = want
        decls = [{"tag": "def", "name": name, "levelParams": PARAMS, "type": ('sort', b), "value": pi,
                  "hints": "abbrev", "safety": "safe", "all": [name]}]
    return decls, levels_equal(a, b)


def show_level(lv):
    k = lv[0]
    if k == 'zero':
        return "0"
    if k == 'param':
        return lv[1][0]
    if k == 'succ':
        return f"s({show_level(lv[1])})"
    return f"{k}({show_level(lv[1])},{show_level(lv[2])})"


# ---- the run ---------------------------------------------------------------------------------------

class Findings:
    def __init__(self, out_dir, keep=4):
        self.out_dir, self.keep = out_dir, keep
        self.counts, self.examples = {}, {}
        os.makedirs(out_dir, exist_ok=True)

    def add(self, cls, key, text, decls=None):
        full = f"{cls} {key}"
        self.counts[full] = self.counts.get(full, 0) + 1
        ex = self.examples.setdefault(full, [])
        if len(ex) < self.keep:
            path = ""
            if decls is not None:
                path = os.path.join(self.out_dir, f"{cls}-{len(self.counts)}-{len(ex)}.ndjson")
                with open(path, "w", encoding="utf-8") as f:
                    f.write(ndjson.unit_text(decls))
            ex.append(f"{text} {os.path.relpath(path, common.REPO) if path else ''}".rstrip())


# ---- equivalence of a mutant with its seed ----------------------------------------------------------

def level_params(e, out, seen):
    """Collects the universe parameter names of a term."""
    if id(e) in seen:
        return
    seen.add(id(e))
    if e[0] in ('sort', 'const'):
        stack = [e[1]] if e[0] == 'sort' else list(e[2])
        while stack:
            lv = stack.pop()
            if lv[0] == 'param':
                out.add(lv[1])
            else:
                stack.extend(lv[1:])
    for i in mutate.children(e):
        level_params(e[i], out, seen)


def canon(e, sigmas, memo):
    """e up to binder names, binder info and level equivalence (levels become value vectors)."""
    got = memo.get(id(e))
    if got is not None:
        return got
    k = e[0]
    if k == 'sort':
        out = (k, tuple(level_value(e[1], s) for s in sigmas))
    elif k == 'const':
        out = (k, e[1], tuple(tuple(level_value(u, s) for s in sigmas) for u in e[2]))
    elif k in ('lam', 'pi'):
        out = (k, canon(e[2], sigmas, memo), canon(e[3], sigmas, memo))
    else:
        out = tuple(canon(x, sigmas, memo) if i in mutate.children(e) else x for i, x in enumerate(e))
    memo[id(e)] = out
    return out


def equivalent(mutant, seed):
    """Is the mutant its seed up to binder names, binder info and level equivalence?"""
    params, seen = set(), set()
    for t in list(mutate.all_terms(mutant)) + list(mutate.all_terms(seed)):
        level_params(t, params, seen)
    params = sorted(params, key=repr)
    if len(params) > 5:
        return False
    sigmas = [dict(zip(params, p)) for p in level.points(len(params))]
    memo = {}

    def one(x):
        out = dict(x)
        for k in ("type", "value"):
            if k in out:
                out[k] = canon(out[k], sigmas, memo)
        if "rules" in out:
            out["rules"] = [(r["ctor"], r["nfields"], canon(r["rhs"], sigmas, memo)) for r in out["rules"]]
        return out

    def whole(decls):
        return [{k: ([one(x) for x in v] if k in ("types", "ctors", "recs") else v) for k, v in d.items()}
                if d["tag"] == "inductive" else one(d) for d in decls]

    return whole(mutant) == whole(seed)


def nanoda_lenient(mutant, seed):
    """Differences nanoda overlooks that carry no meaning: `all` lists, the order of constructor
    records, and in recursor rules the binder domains and identity redexes (nanoda compares rules
    by definitional equality, and iota substitutes into a rule body without reading its domains)."""
    memo = {}

    def rule_term(e):
        while e[0] == 'app' and e[1][0] == 'lam' and e[1][3] == ('bvar', 0):
            e = e[2]
        got = memo.get(id(e))
        if got is None:
            if e[0] in ('lam', 'pi'):
                got = (e[0], rule_term(e[3]))
            else:
                kids = mutate.children(e)
                got = tuple(rule_term(x) if i in kids else x for i, x in enumerate(e))
            memo[id(e)] = got
        return got

    def norm(d):
        out = {k: v for k, v in d.items() if k != "all"}
        if d["tag"] == "inductive":
            for part in ("types", "recs"):
                out[part] = [{k: v for k, v in x.items() if k != "all"} for x in d[part]]
            out["ctors"] = sorted(d["ctors"], key=lambda c: repr(c["name"]))
            for x in out["recs"]:
                x["rules"] = [dict(rl, rhs=rule_term(rl["rhs"])) for rl in x["rules"]]
        return out

    return [norm(d) for d in mutant] == [norm(d) for d in seed]


def judge_disagreement(found, res, tag, what, decls):
    v = kernels.verdicts(res)
    if "C" in v:
        found.add("CRASH", v, f"{tag} {what}: {kernels.describe(res)}", decls)
    elif not kernels.agree(res):
        found.add("DISAGREE", f"tlc={v[0]} lean={v[1]} nanoda={v[2]}", f"{tag} {what}: {kernels.describe(res)}", decls)


def run_levels(checkers, found, seed, count):
    r = random.Random(f"klevel/{seed}")
    cases = [level_case(r, k) for k in range(count)]
    results = checkers.check_many([c[0] for c in cases])
    for (decls, truth), res in zip(cases, results):
        v = kernels.verdicts(res)
        shown = " ; ".join(f"{show_level(d['type'][1])} := " +
                           (show_level(d['value'][1]) if d['value'][0] == 'sort' else d['value'][0])
                           for d in decls if d["type"][0] == 'sort')
        for i, k in enumerate(kernels.KERNELS):
            if v[i] == "A" and not truth:
                found.add("BAD-ACCEPTED", k, f"level claim {shown}: {kernels.describe(res)}", decls)
            elif v[i] == "R" and truth:
                found.add("LEVEL-MISSED", k, f"level claim {shown}: {res[k][1][:120]}", decls)
        if "C" in v:
            judge_disagreement(found, res, "level", shown, decls)


def run_streams(checkers, found, seeds, mutants_per_seed, seed, log=print):
    results = checkers.check_many([s[1] for s in seeds])
    accepted = []
    for (tag, decls, expect, roots), res in zip(seeds, results):
        v = kernels.verdicts(res)
        what = "+".join(roots)
        if "C" in v:
            found.add("CRASH", v, f"{tag} {what}: {kernels.describe(res)}", decls)
        elif expect:
            for i, k in enumerate(kernels.KERNELS):
                if v[i] == "R":
                    found.add("SEED-REFUSED", k, f"{tag} {what}: {res[k][1][:200]}", decls)
            if v == "AAA":
                accepted.append((tag, decls))
        else:
            for i, k in enumerate(kernels.KERNELS):
                if v[i] == "A":
                    found.add("BAD-ACCEPTED", k, f"{tag} {what}", decls)
        judge_disagreement(found, res, tag, what, decls)
    r = random.Random(f"mutate/{seed}")
    pool = [d for _, decls in accepted for d in decls]
    batch = []
    for tag, decls in accepted:
        for m in range(mutants_per_seed):
            mutant, what = mutate.mutate(r, decls, pool, checkers.base)
            batch.append((f"{tag}.m{m}", mutant, what, decls))
    stats = {}
    for start in range(0, len(batch), 2000):
        chunk = batch[start:start + 2000]
        for (tag, decls, what, orig), res in zip(chunk, checkers.check_many([c[1] for c in chunk])):
            v = kernels.verdicts(res)
            stats[v] = stats.get(v, 0) + 1
            if "C" in v or kernels.agree(res):
                judge_disagreement(found, res, tag, what, decls)
            elif v[0] != v[1]:
                # tlc's level check is complete and Lean's is not: a mutant equal to its seed up to
                # level equivalence may be accepted by tlc and refused by Lean.
                same = v[:2] == "AR" and equivalent(decls, orig)
                cls = "LEAN-INCOMPLETE" if same else "DISAGREE"
                found.add(cls, f"tlc={v[0]} lean={v[1]} nanoda={v[2]} {what}", f"{tag}: {kernels.describe(res)}", decls)
            else:  # tlc and Lean agree, nanoda differs
                if v[2] == "A" and nanoda_lenient(decls, orig):
                    cls, kind = "NANODA-LENIENT", what
                elif v[2] == "R" and equivalent(decls, orig):
                    cls, kind = "NANODA-STRICT", what
                else:
                    cls, kind = "NANODA", what if v[2] == "A" else what.split(".")[0]
                found.add(cls, f"tlc={v[0]} nanoda={v[2]} {kind}", f"{tag}: {kernels.describe(res)}", decls)
    return len(accepted), len(batch), stats


def fuzz(work, seed, programs, count, mutants_per_seed, level_cases, jobs=None, log=print):
    """Returns ({class key: (count, [examples])}, {"accepted": n, "mutants": n})."""
    checkers = kernels.Checkers(os.path.join(work, "kernel"), jobs=jobs)
    found = Findings(os.path.join(work, "findings"))
    exporter, names = build_exporter(work)
    if level_cases:
        run_levels(checkers, found, seed, level_cases)
    seeds = []
    with ThreadPoolExecutor(min(programs or 1, checkers.jobs)) as pool:
        for got in pool.map(lambda k: lean_seeds(work, exporter, names, seed * 1000 + k, count), range(programs)):
            seeds.extend(got)
    acc, mut, stats = run_streams(checkers, found, seeds, mutants_per_seed, seed, log) if seeds else (0, 0, {})
    log(f"kernel: seed={seed} levels={level_cases} seeds={len(seeds)} accepted={acc} mutants={mut} "
        f"mutant verdicts(tlc,lean,nanoda)={stats} findings={found.counts}")
    found_all = {c: (found.counts[c], found.examples.get(c, [])) for c in found.counts}
    return found_all, {"accepted": acc, "mutants": mut}
