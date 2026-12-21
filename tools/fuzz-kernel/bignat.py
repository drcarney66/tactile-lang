"""Differential fuzzing of kernel/bignat.tl against Lean's Nat.

The driver (bignat_driver.tl) is compiled from this tree through the C target and calls the
kernel's own BigNat operations. The oracle (bignat_oracle.lean) computes the same case file with
Lean's Nat. Any differing line, or a driver crash, is a finding.
"""

import os
import random

import common

OPS = {
    0: "add", 1: "sub", 2: "mul", 3: "div", 4: "rem", 5: "gcd", 6: "land", 7: "lor", 8: "lxor",
    9: "shl", 10: "shr", 11: "pow", 12: "cmp_bn", 13: "eq_bn", 14: "le_bn", 15: "lt_bn", 16: "succ",
    17: "pred", 18: "to_dec_string", 19: "from_dec_bytes", 20: "to_u64_opt", 21: "from_u64",
    22: "div_rem", 23: "is_zero",
}
BINARY = [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 22]
UNARY = [16, 17, 18, 20, 23]
EXTREME = [0, 1, 2, 3, 0x7FFFFFFF, 0x80000000, 0x80000001, 0xFFFFFFFE, 0xFFFFFFFF]
LENGTHS = [0, 1, 1, 1, 2, 2, 2, 3, 3, 4, 5, 6, 8, 12, 16]
LONG_LENGTHS = [31, 32, 33, 64, 65, 100, 200]


def limbs(n):
    out = []
    while n:
        out.append(n & 0xFFFFFFFF)
        n >>= 32
    return out


def gen_nat(r, long_ok=True):
    style = r.randrange(10)
    n = r.choice(LONG_LENGTHS if long_ok and r.random() < 0.03 else LENGTHS)
    if style == 0:
        k = r.choice([0, 1, 31, 32, 33, 63, 64, 65, 95, 96, 97, 127, 128, 129, 32 * n, 32 * n + 1])
        return max(0, (1 << k) + r.choice([-2, -1, 0, 1, 2]))
    if style == 1:
        return (1 << (32 * n)) - 1
    if style in (2, 3, 4):
        v = 0
        for i in range(n):
            v |= r.choice(EXTREME) << (32 * i)
        return v
    if style == 5:
        v = 0
        for i in range(n):
            v |= (r.choice(EXTREME) if r.random() < 0.5 else r.getrandbits(32)) << (32 * i)
        return v
    if style == 6:
        return r.randrange(0, 20)
    return r.getrandbits(32 * n) if n else 0


def gen_pair(r):
    a = gen_nat(r)
    style = r.randrange(8)
    if style == 0:
        return a, a
    if style == 1:
        return a, a + r.choice([1, 2, 0xFFFFFFFF, 1 << 32])
    if style == 2:
        return a, max(0, a - r.choice([1, 2, 0xFFFFFFFF, 1 << 32]))
    if style == 3:
        # quotient/remainder shaped: hits Knuth D's qhat correction and add-back paths
        d, q = gen_nat(r), gen_nat(r)
        rem = max(0, d - r.choice([1, 2, 3, 1 << 32])) if d else 0
        return d * q + rem, d
    if style == 4:
        d = gen_nat(r)
        q = (1 << (32 * r.randrange(1, 4))) - r.choice([1, 2])
        return d * q + r.choice([0, 1, max(0, d - 1)]), d
    return a, gen_nat(r)


def gen_shift(r):
    s = r.randrange(6)
    if s == 0:
        return r.choice([0, 1, 31, 32, 33, 63, 64, 65, 96, 128])
    if s == 1:
        return r.randrange(0, 600)
    if s == 2:
        return r.randrange(0, 100_000) if r.random() < 0.1 else r.randrange(0, 2000)
    if s == 3:
        return r.choice([1 << 31, 1 << 32, (1 << 32) + 1, 1 << 63, (1 << 64) - 1, 1 << 64, (1 << 64) + 5])
    return r.randrange(0, 200)


def gen_case(r):
    k = r.randrange(100)
    if k < 62:
        op = r.choice(BINARY)
        a, b = gen_pair(r)
        return op, limbs(a), limbs(b)
    if k < 70:
        op = r.choice(UNARY)
        return op, limbs(gen_nat(r)), []
    if k < 78:
        return 9, limbs(gen_nat(r)), limbs(gen_shift(r))
    if k < 86:
        return 10, limbs(gen_nat(r)), limbs(gen_shift(r))
    if k < 93:
        b = r.choice([0, 1, 2, 3, 5, 10, 0xFFFFFFFF, 1 << 32, (1 << 64) - 1, gen_nat(r, long_ok=False) % (1 << 160)])
        if r.random() < 0.1:
            e = r.choice([1 << 31, 1 << 32, 1 << 64, (1 << 64) - 1, (1 << 30) + 1])
        else:
            e = r.randrange(0, 40) if r.random() < 0.7 else r.randrange(0, 700)
        return 11, limbs(b), limbs(e)
    if k < 97:
        n = r.choice([0, 1, 2, 8, 9, 10, 17, 18, 19, 20, 27, 40, 100])
        s = "".join(r.choice("0123456789") if r.random() < 0.97 else r.choice("0 a-_") for _ in range(n))
        if r.random() < 0.3:
            s = "0" * r.randrange(1, 20) + s
        return 19, [ord(c) for c in s], []
    v = gen_nat(r, long_ok=False) % (1 << 64)
    return 21, limbs(v), []


def line(case):
    op, a, b = case
    return " ".join(map(str, [op, len(a), *a, len(b), *b]))


def run_pair(driver, oracle, cases, path):
    with open(path, "w") as f:
        f.write("".join(line(c) + "\n" for c in cases))
    rc_d, out_d = common.run(common.unlimited([driver, path]), timeout=600)
    rc_o, out_o = common.run(common.unlimited([oracle, path]), timeout=600)
    if rc_o != 0 or len(out_o.splitlines()) != len(cases):
        raise RuntimeError(f"Lean oracle failed (rc={rc_o}): {out_o[-500:]}")
    return rc_d, out_d.splitlines(), out_o.splitlines()


def check(driver, oracle, cases, work, tag):
    """Returns a list of (case, got, want) mismatches."""
    path = os.path.join(work, f"bignat_{tag}.txt")
    rc, got, want = run_pair(driver, oracle, cases, path)
    if rc == 0 and got == want:
        return []
    if rc != 0 and len(cases) > 1:
        mid = len(cases) // 2
        return check(driver, oracle, cases[:mid], work, tag) + check(driver, oracle, cases[mid:], work, tag)
    if rc != 0:
        return [(cases[0], f"crash rc={rc}", want[0])]
    return [(c, g, w) for c, g, w in zip(cases, got + [""] * len(cases), want) if g != w]


def shrink(driver, oracle, bad, work):
    """Greedily drop and simplify limbs while the mismatch persists."""
    case = bad[0]
    changed = True
    steps = 0
    while changed and steps < 200:
        changed = False
        op, a, b = case
        candidates = []
        for side, v in (("a", a), ("b", b)):
            for i in range(len(v)):
                for nv in (v[:i] + v[i + 1:], v[:i] + [1] + v[i + 1:], v[:i] + [0xFFFFFFFF] + v[i + 1:]):
                    if op != 19 and nv and nv[-1] == 0:
                        continue
                    if nv != v:
                        candidates.append((op, nv, b) if side == "a" else (op, a, nv))
        for cand in candidates:
            steps += 1
            if (len(cand[1]) + len(cand[2]), sum(cand[1]) + sum(cand[2])) >= (len(a) + len(b), sum(a) + sum(b)):
                continue
            res = check(driver, oracle, [cand], work, "shrink")
            if res:
                case, changed = cand, True
                break
    return check(driver, oracle, [case], work, "shrink")[0]


def build(work):
    driver = common.tactile_exe("bignat_driver", os.path.join(common.HERE, "bignat_driver.tl.in"), work,
                                ["door", "export", "kernel", "lang", "pcb", "std", "tactics_api", "tcb", "term"])
    oracle = common.lean_exe("bignat_oracle", os.path.join(common.HERE, "bignat_oracle.lean"), work)
    return driver, oracle


def fuzz(work, seed, rounds, per_round, log=print):
    """Runs rounds of random cases; returns (findings, cases run). No findings means all agreed."""
    driver, oracle = build(work)
    findings = []
    total = 0
    for k in range(rounds):
        r = random.Random(f"bignat/{seed}/{k}")
        cases = [gen_case(r) for _ in range(per_round)]
        bad = check(driver, oracle, cases, work, "round")
        total += len(cases)
        if bad:
            seen = set()
            for c, g, w in bad:
                if c[0] in seen:
                    continue
                seen.add(c[0])
                sc, sg, sw = shrink(driver, oracle, (c, g, w), work)
                findings.append(f"bignat {OPS[sc[0]]}: case `{line(sc)}` kernel `{sg[:200]}` lean `{sw[:200]}`")
            break
    log(f"bignat: seed={seed} cases={total} mismatches={len(findings)}")
    return findings, total
