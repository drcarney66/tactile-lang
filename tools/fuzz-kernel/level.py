"""Differential fuzzing of kernel/level.tl.

Cases are small universe-level DAGs. The driver (level_driver.tl) builds them with the kernel's
own `mk_*` constructors and answers queries; the oracle (level_oracle.lean) gives the exact answer
over all universe assignments, plus what Lean's own level algorithm says.

Finding classes:
  UNSOUND     the kernel says `≤`/`=`/zero/nonzero holds and it does not   (critical)
  ATOMS       the normal form of a node denotes another value than the node (critical)
  SUBST       substitution changed the meaning                              (critical)
  INCOMPLETE  is_leq/is_eq says no and the statement holds
  LEAN-ONLY   Lean accepts and the kernel does not
"""

import multiprocessing
import os
import random

import common

NPARAMS = 3
HUGE = 10 ** 9
ZERO, SUCC, MAX, IMAX, PARAM = 0, 1, 2, 3, 4
Q_LEQ, Q_EQ, Q_LEQ_FAST, Q_EQ_FAST, Q_ZERO, Q_NONZERO, Q_ATOMS, Q_SUBST = range(8)
QNAMES = ["is_leq", "is_eq", "is_leq_fast", "is_eq_fast", "is_zero", "is_nonzero", "atoms", "subst"]


def points(n=NPARAMS):
    """Assignments of n parameters that decide `≤` between levels (level_oracle.lean explains why)."""
    out = []
    for mask in range(2 ** n):
        base = tuple(0 if (mask >> j) & 1 else 1 for j in range(n))
        out.append(base)
        for j in range(n):
            if not (mask >> j) & 1:
                out.append(base[:j] + (HUGE,) + base[j + 1:])
    return out


POINTS = points()


def evaluate(nodes, sigma):
    """Value of every node of the DAG under the assignment sigma (a function of the name id)."""
    vals = []
    for op, a, b in nodes:
        if op == ZERO:
            v = 0
        elif op == SUCC:
            v = vals[a] + 1
        elif op == MAX:
            v = max(vals[a], vals[b])
        elif op == IMAX:
            v = 0 if vals[b] == 0 else max(vals[a], vals[b])
        else:
            v = sigma(a)
        vals.append(v)
    return vals


def vectors(nodes):
    cols = [evaluate(nodes, lambda n, s=s: s[n] if n < NPARAMS else 0) for s in POINTS]
    return [tuple(col[k] for col in cols) for k in range(len(nodes))]


def parse_dag(toks, i):
    """`D n (id tag a b)* root` from the driver: returns (nodes, index past it)."""
    if toks[i] != "D":
        raise ValueError(f"bad DAG token {toks[i]!r}")
    n = int(toks[i + 1])
    i += 2
    ids, nodes = {}, []
    for _ in range(n):
        ident, tag, a, b = (int(t) for t in toks[i:i + 4])
        i += 4
        if tag == SUCC:
            a = ids[a]
        elif tag in (MAX, IMAX):
            a, b = ids[a], ids[b]
        ids[ident] = len(nodes)
        nodes.append((tag, a, b))
    root = ids[int(toks[i])]
    return nodes[:root + 1], i + 1


def dag_vector(dag):
    cols = [evaluate(dag, lambda n, s=s: s[n] if n < NPARAMS else 0)[-1] for s in POINTS]
    return tuple(cols)


def show(nodes):
    memo = []
    for op, a, b in nodes:
        if op == ZERO:
            memo.append("0")
        elif op == SUCC:
            memo.append(f"s({memo[a]})")
        elif op == MAX:
            memo.append(f"max({memo[a]},{memo[b]})")
        elif op == IMAX:
            memo.append(f"imax({memo[a]},{memo[b]})")
        else:
            memo.append("uvw"[a] if a < 3 else f"p{a}")
    return memo


# ---- generation ---------------------------------------------------------------------------------

def gen_dag(r):
    nodes = [(PARAM, r.randrange(NPARAMS), 0)]
    size = r.choice([2, 3, 4, 5, 6, 8, 10, 12, 16])
    weights = r.choice([(2, 3, 4), (1, 2, 6), (3, 3, 3), (1, 5, 3)])
    while len(nodes) < size:
        k = r.randrange(12)
        if k == 0:
            nodes.append((ZERO, 0, 0))
        elif k <= 2:
            nodes.append((PARAM, r.randrange(NPARAMS), 0))
        else:
            op = r.choices([SUCC, MAX, IMAX], weights)[0]
            n = len(nodes)
            pick = lambda: n - 1 - min(n - 1, int(r.expovariate(0.5)))
            nodes.append((op, pick(), pick() if op != SUCC else 0))
    return nodes


def gen_queries(r, nodes):
    n = len(nodes)
    qs = []
    for _ in range(r.choice([3, 6, 10])):
        i, j = r.randrange(n), r.randrange(n)
        for kind in (Q_LEQ, Q_EQ, Q_LEQ_FAST, Q_EQ_FAST):
            qs.append((kind, i, j, 0))
    for i in range(n):
        qs.append((Q_ATOMS, i, 0, 0))
        if r.random() < 0.3:
            qs.append((Q_ZERO, i, 0, 0))
            qs.append((Q_NONZERO, i, 0, 0))
    for _ in range(3):
        qs.append((Q_SUBST, r.randrange(n), r.randrange(NPARAMS), r.randrange(n)))
    return qs


def trees_up_to(size):
    """Every level tree with at most `size` constructors over 0, u and v, as DAG node lists."""
    by = {1: [[(ZERO, 0, 0)], [(PARAM, 0, 0)], [(PARAM, 1, 0)]]}
    for n in range(2, size + 1):
        out = []
        for t in by[n - 1]:
            out.append(t + [(SUCC, len(t) - 1, 0)])
        for i in range(1, n - 1):
            for x in by[i]:
                for y in by[n - 1 - i]:
                    shifted = [(op, a + len(x), b + len(x)) if op in (SUCC, MAX, IMAX) else (op, a, b)
                               for op, a, b in y]
                    for op in (MAX, IMAX):
                        out.append(x + shifted + [(op, len(x) - 1, len(x) + len(y) - 1)])
        by[n] = out
    return [t for n in range(1, size + 1) for t in by[n]]


def pair_case(x, y):
    shifted = [(op, a + len(x), b + len(x)) if op in (SUCC, MAX, IMAX) else (op, a, b) for op, a, b in y]
    nodes = x + shifted
    i, j = len(x) - 1, len(nodes) - 1
    qs = [(Q_LEQ, i, j, 0), (Q_EQ, i, j, 0), (Q_LEQ_FAST, i, j, 0), (Q_EQ_FAST, i, j, 0),
          (Q_ATOMS, j, 0, 0), (Q_ZERO, j, 0, 0), (Q_NONZERO, j, 0, 0), (Q_SUBST, i, 0, j)]
    return nodes, qs


# ---- running ------------------------------------------------------------------------------------

def encode(case):
    nodes, qs = case
    parts = [len(nodes)]
    for nd in nodes:
        parts.extend(nd)
    parts.append(len(qs))
    for q in qs:
        parts.extend(q)
    return " ".join(map(str, parts))


def judge(case, got, want):
    """Findings for one case: a list of (class, query, detail)."""
    nodes, qs = case
    vecs = vectors(nodes)
    out = []
    gi, wi = 0, 0
    for q in qs:
        kind, i, j, k = q
        if gi >= len(got):
            out.append(("CRASH", q, "driver stopped"))
            return out
        g = got[gi]
        gi += 1
        if kind <= Q_NONZERO:
            sem, lean = want[wi].split()
            wi += 1
            truth = {
                Q_LEQ: all(a <= b for a, b in zip(vecs[i], vecs[j])),
                Q_EQ: vecs[i] == vecs[j],
                Q_ZERO: all(a == 0 for a in vecs[i]),
                Q_NONZERO: all(a >= 1 for a in vecs[i]),
            }[{Q_LEQ_FAST: Q_LEQ, Q_EQ_FAST: Q_EQ}.get(kind, kind)]
            if (sem == "1") != truth:
                raise RuntimeError(f"harness: Lean and Python semantics disagree on {encode(case)} {q}")
            yes = g == "B 1"
            if yes and not truth:
                out.append(("UNSOUND", q, "kernel says yes, false"))
            if not yes and truth and kind in (Q_LEQ, Q_EQ):
                out.append(("INCOMPLETE", q, "kernel says no, true"))
            if not yes and lean == "1" and kind in (Q_LEQ, Q_EQ):
                out.append(("LEAN-ONLY", q, "Lean says yes, kernel no"))
        elif kind == Q_ATOMS:
            body = g[2:].split(" ; ")
            if body[0] == "OUT" or int(body[0]) != len(body) - 1:
                out.append(("ATOMS", q, g))
                continue
            vec = [0] * len(POINTS)
            for atom in body[1:]:
                toks = atom.split()
                off = int(toks[0])
                if toks[1] == "C":
                    base = [0] * len(POINTS)
                else:
                    base = dag_vector(parse_dag(toks, 1)[0])
                vec = [max(v, b + off) for v, b in zip(vec, base)]
            if tuple(vec) != vecs[i]:
                out.append(("ATOMS", q, g))
        else:
            res = parse_dag(g.split(), 1)[0]
            want_vec = []
            for s in POINTS:
                base = evaluate(nodes, lambda n: s[n] if n < NPARAMS else 0)
                sub = evaluate(nodes, lambda n: base[k] if n == j else (s[n] if n < NPARAMS else 0))
                want_vec.append(sub[i])
            if dag_vector(res) != tuple(want_vec):
                out.append(("SUBST", q, g))
    return out


def nlines(case, lean=False):
    qs = case[1]
    return sum(1 for q in qs if q[0] <= Q_NONZERO) if lean else len(qs)


def run_cases(driver, oracle, cases, work, tag):
    """Returns (findings, crashed): findings as (case, class, query, detail)."""
    path = os.path.join(work, f"level_{tag}.txt")
    with open(path, "w") as f:
        f.write("".join(encode(c) + "\n" for c in cases))
    rc_d, out_d = common.run(common.unlimited([driver, path]), timeout=600)
    if rc_d != 0:
        if len(cases) > 1:
            mid = len(cases) // 2
            return (run_cases(driver, oracle, cases[:mid], work, tag)
                    + run_cases(driver, oracle, cases[mid:], work, tag))
        return [(cases[0], "CRASH", cases[0][1][0], f"driver rc={rc_d}: {out_d[-200:]}")]
    rc_o, out_o = common.run(common.unlimited([oracle, path]), timeout=600)
    got, want = out_d.splitlines(), out_o.splitlines()
    if rc_o != 0 or len(want) != sum(nlines(c, lean=True) for c in cases):
        raise RuntimeError(f"Lean oracle failed (rc={rc_o}): {out_o[-500:]}")
    found, gi, wi = [], 0, 0
    for c in cases:
        n, m = nlines(c), nlines(c, lean=True)
        for cls, q, detail in judge(c, got[gi:gi + n], want[wi:wi + m]):
            found.append((c, cls, q, detail))
        gi, wi = gi + n, wi + m
    return found


def prune(nodes, q):
    """The sub-DAG the query needs, with node references renumbered."""
    kind, i, j, k = q
    roots = [i]
    if kind <= Q_EQ_FAST:
        roots.append(j)
    if kind == Q_SUBST:
        roots.append(k)
    keep, stack = set(), list(roots)
    while stack:
        n = stack.pop()
        if n in keep:
            continue
        keep.add(n)
        op, a, b = nodes[n]
        if op == SUCC:
            stack.append(a)
        elif op in (MAX, IMAX):
            stack.extend((a, b))
    order = sorted(keep)
    idx = {n: p for p, n in enumerate(order)}
    out = []
    for n in order:
        op, a, b = nodes[n]
        if op == SUCC:
            out.append((op, idx[a], 0))
        elif op in (MAX, IMAX):
            out.append((op, idx[a], idx[b]))
        else:
            out.append((op, a, b))
    nq = (kind, idx[i], idx[j] if kind <= Q_EQ_FAST else j, idx[k] if kind == Q_SUBST else 0)
    return out, [nq]


def shrink(driver, oracle, case, cls, q, work):
    cur = prune(case[0], q)

    def still(c):
        return any(f[1] == cls for f in run_cases(driver, oracle, [c], work, "shrink"))

    if not still(cur):
        return case, q  # needs the history of the arena; keep the whole case
    changed, steps = True, 0
    while changed and steps < 300:
        changed = False
        nodes, qs = cur
        for n in range(len(nodes)):
            op, a, b = nodes[n]
            cands = []
            if op in (SUCC, MAX, IMAX):
                children = [a] if op == SUCC else [a, b]
                for ch in children:
                    # redirect every reference to n to one of its children
                    repl = [(o, ch if o in (SUCC, MAX, IMAX) and x == n else x,
                             ch if o in (MAX, IMAX) and y == n else y) for o, x, y in nodes]
                    kind, i, j, k = qs[0]
                    nq = (kind, ch if i == n else i, ch if kind <= Q_EQ_FAST and j == n else j,
                          ch if kind == Q_SUBST and k == n else k)
                    cands.append((repl, nq))
                cands.append((nodes[:n] + [(ZERO, 0, 0)] + nodes[n + 1:], qs[0]))
            for repl, nq in cands:
                cand = prune(repl, nq)
                steps += 1
                if len(cand[0]) < len(nodes) or sum(o for o, _, _ in cand[0]) < sum(o for o, _, _ in nodes):
                    if still(cand):
                        cur, changed = cand, True
                        break
            if changed:
                break
    return cur, cur[1][0]


def describe(case, q, detail):
    nodes = case[0]
    names = show(nodes)
    kind, i, j, k = q
    if kind <= Q_EQ_FAST:
        what = f"{QNAMES[kind]}({names[i]}, {names[j]})"
    elif kind == Q_SUBST:
        what = f"subst({names[i]}, {'uvw'[j]} := {names[k]})"
    else:
        what = f"{QNAMES[kind]}({names[i]})"
    return f"{what}: {detail[:160]} [case `{encode(case)[:400]}`]"


def build(work):
    driver = common.tactile_exe("level_driver", os.path.join(common.HERE, "level_driver.tl.in"), work,
                                ["door", "export", "kernel", "lang", "pcb", "std", "tactics_api", "tcb", "term"])
    oracle = common.lean_exe("level_oracle", os.path.join(common.HERE, "level_oracle.lean"), work)
    return driver, oracle


class Tally:
    """Counts findings per class and keeps a few shrunk examples of each."""

    def __init__(self, driver, oracle, work, keep=3):
        self.driver, self.oracle, self.work, self.keep = driver, oracle, work, keep
        self.counts, self.examples = {}, {}

    def add(self, found):
        for case, cls, q, detail in found:
            self.counts[cls] = self.counts.get(cls, 0) + 1
            ex = self.examples.setdefault(cls, [])
            if len(ex) < self.keep:
                sc, sq = shrink(self.driver, self.oracle, case, cls, q, self.work)
                text = describe(sc, sq, detail if sc == case else cls)
                if text not in ex:
                    ex.append(text)


def batch_cases(spec, trees):
    """The cases of one batch; a batch is named so that any finding can be regenerated."""
    kind, seed, start, count = spec
    if kind == "pairs":  # all ordered pairs of the small trees
        n = len(trees)
        return [pair_case(trees[p // n], trees[p % n]) for p in range(start, min(start + count, n * n))]
    r = random.Random(f"level/{kind}/{seed}/{start}")
    if kind == "sample":  # random pairs of larger trees
        big = trees
        return [pair_case(r.choice(big), r.choice(big)) for _ in range(count)]
    cases = []
    for _ in range(count):
        nodes = gen_dag(r)
        cases.append((nodes, gen_queries(r, nodes)))
    return cases


_WORKER = {}


def _init(driver, oracle, work, exhaustive, sample_size):
    _WORKER.update(driver=driver, oracle=oracle, work=work,
                   pairs=trees_up_to(exhaustive), sample=trees_up_to(sample_size))


def _batch(spec):
    w = os.path.join(_WORKER["work"], f"w{os.getpid()}")
    os.makedirs(w, exist_ok=True)
    cases = batch_cases(spec, _WORKER["sample" if spec[0] == "sample" else "pairs"])
    found = run_cases(_WORKER["driver"], _WORKER["oracle"], cases, w, "b")
    per_class = {}
    for f in found:
        per_class.setdefault(f[1], []).append(f)
    return len(cases), {c: (len(v), v[:2]) for c, v in per_class.items()}


def fuzz(work, seed, rounds, per_round, exhaustive=4, sample=0, sample_size=6, jobs=1, log=print):
    """All pairs of trees up to `exhaustive`, `sample` random pairs of trees up to `sample_size`,
    then `rounds` batches of random DAGs. Returns ({class: (count, [examples])}, cases run)."""
    driver, oracle = build(work)
    n_pairs = len(trees_up_to(exhaustive)) ** 2
    specs = [("pairs", seed, s, 2000) for s in range(0, n_pairs, 2000)]
    specs += [("sample", seed, s, 2000) for s in range(0, sample, 2000)]
    specs += [("dag", seed, k, per_round) for k in range(rounds)]
    args = (driver, oracle, work, exhaustive, sample_size if sample else 1)
    if jobs > 1:
        with multiprocessing.Pool(jobs, initializer=_init, initargs=args) as pool:
            results = pool.map(_batch, specs, chunksize=1)
    else:
        _init(*args)
        results = [_batch(s) for s in specs]
    tally = Tally(driver, oracle, work)
    total, counts = 0, {}
    for n, per_class in results:
        total += n
        for cls, (count, examples) in per_class.items():
            counts[cls] = counts.get(cls, 0) + count
            if len(tally.examples.get(cls, [])) < tally.keep:
                tally.add(examples)
    log(f"level: seed={seed} trees<={exhaustive} all pairs={n_pairs}, sampled={sample}, "
        f"dag batches={rounds}x{per_round}, cases={total} findings={counts}")
    return {c: (counts[c], tally.examples.get(c, [])) for c in counts}, total
