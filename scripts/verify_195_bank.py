#!/usr/bin/env python3
"""
Hardened pure-stdlib exact rational verifier for Erdős Problem #195 (rank-growth lower bounds).

Properties:
  - Zero external dependencies (Python 3 stdlib only, exact `fractions.Fraction`).
  - 100% safe under `python3 -O` (ZERO bare `assert` statements; explicit
    `VerificationError(ValueError)` raised on every invariant violation).
  - Strict JSON parser rejecting duplicate keys (`object_pairs_hook`), float
    literals (`parse_float`), non-finite literals (`parse_constant`), and
    unknown or missing top-level / per-constraint keys.
  - Strict CLI requiring explicit `--cert <path>` OR `--self-test` (bare
    invocation exits non-zero).
  - Exact downward decimal truncation (`trunc_decimal`) that NEVER rounds up.
  - Full `--self-test` verifying:
      1. Tier 1 promoted Lean unconditional certificate `uncondCertR5`
         (`6903/2000 = 3.4515 > 2 + sqrt(2)`) parsed directly from
         `Erdos195/RankGrowth.lean`.
      2. Tier 2 exact rational multi-scale LP certificates:
         `cert_multiscale_b_r5.json` (`3.7386045480`),
         `attempt_10_cert.json` (`3.71833128`), and `attempt_9_cert.json` (`3.7129317255`).
      3. Dual-support vs primal-pool consistency audit on `#10`.
      4. Continuum relaxation diagnostics on `attempt_8_ceiling.json` and
         `attempt_10_ceiling.json` (unadjusted `CoreZ` envelopes on
         `attempt_10_ceiling.json`—nonnegative everywhere, exact slack 0 at
         2/7, strictly positive above 1/2—plus exact out-of-pool `Overlap`,
         `AP4`, `Fork6`, `Tri`, and `TriLow` refutations).
      5. Historical baseline audit (embedded copy of `verify_195_bound.py`:
         exact `153022839807172747/44716997325000000`, `70` breakpoints incl. 0,
         downward `3.4220285117 < 3.422028512`).
      6. 17 planted negative controls (duplicate JSON keys, unknown keys, float
         and NaN literals, invalid weights/bounds/cells/overlap/ZeroE/PairCycle/etc.).
"""

import argparse
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
import json
from math import prod
from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parents[1]
DEEP_A = ROOT / "data"
LEAN_RANK = ROOT / "Erdos195" / "RankGrowth.lean"
ZERO, ONE = F(0), F(1)


class VerificationError(ValueError):
    """Raised on any verification failure (always enforced, even under `python3 -O`)."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def trunc_decimal(q: F, digits: int = 10) -> str:
    """Exact downward (floor) decimal truncation of a nonnegative rational."""
    require(q >= ZERO, f"trunc_decimal expects nonnegative rational, got {q}")
    scale = 10 ** digits
    scaled = (q.numerator * scale) // q.denominator
    whole, frac = divmod(scaled, scale)
    return f"{whole}.{frac:0{digits}d}"


def strict_loads(text: str):
    """Strict JSON loader rejecting duplicate keys, floats, and NaN/Infinity literals."""

    def no_dups(pairs):
        obj = {}
        for k, v in pairs:
            if k in obj:
                raise VerificationError(f"Duplicate JSON key detected: {k!r}")
            obj[k] = v
        return obj

    def reject_float(s: str):
        raise VerificationError(f"Floating-point JSON literal forbidden in exact certificate: {s!r}")

    def reject_constant(s: str):
        raise VerificationError(f"Non-finite JSON constant forbidden: {s!r}")

    try:
        return json.loads(
            text,
            object_pairs_hook=no_dups,
            parse_float=reject_float,
            parse_constant=reject_constant,
        )
    except json.JSONDecodeError as exc:
        raise VerificationError(f"Invalid JSON: {exc}") from exc


def parse_rational(v, label: str = "value") -> F:
    """Parse an exact rational from str, int (excluding bool), or Fraction."""
    if type(v) is F:
        return v
    if type(v) is int:
        return F(v)
    if type(v) is str:
        s = v.strip()
        require(
            bool(re.fullmatch(r"-?\d+(?:/\d+)?", s)),
            f"Invalid exact rational string for {label}: {v!r}",
        )
        try:
            return F(s)
        except ZeroDivisionError as exc:
            raise VerificationError(f"Zero denominator in {label}: {v!r}") from exc
    raise VerificationError(f"Expected str/int/Fraction for {label}, got {type(v).__name__}")


def parse_strict_int(v, label: str = "int") -> int:
    """Parse an exact integer (rejecting booleans and non-integer rationals)."""
    if type(v) is int:
        return v
    if type(v) is str:
        s = v.strip()
        require(bool(re.fullmatch(r"-?\d+", s)), f"Expected integer for {label}, got {v!r}")
        return int(s)
    if type(v) is F:
        require(v.denominator == 1, f"Expected integer Fraction for {label}, got {v}")
        return int(v.numerator)
    raise VerificationError(f"Expected integer for {label}, got {type(v).__name__}")


def edges(grid: list[F]) -> list[tuple[F, F]]:
    return list(zip([ZERO] + grid, grid + [ONE]))


@lru_cache(None)
def extremal(k: int, length: int) -> int:
    if k < length:
        return k
    best = extremal(k - 1, length)

    def extend(i: int, bits: int, need: int) -> bool:
        if not need:
            return True
        if extremal(k - i, length) < need:
            return False
        for d in range(1, i // (length - 1) + 1):
            if all((bits >> (i - j * d)) & 1 for j in range(1, length)):
                break
        else:
            if extend(i + 1, bits | (1 << i), need - 1):
                return True
        return extend(i + 1, bits, need)

    return best + (1 if extend(1, 1, best) else 0)


def verify_core(a: F, b: F, c: F, js) -> None:
    require(ZERO < a < b <= c < ONE, f"Invalid CoreZ thresholds: ({a}, {b}, {c})")
    require(type(js) is list and 3 <= len(js) <= 16, f"Invalid CoreZ J length: {js!r}")
    for j in js:
        require(type(j) is int and j > 0, f"CoreZ J entries must be positive ints, got {j!r}")
    require(len(set(js)) == len(js), "Duplicate entries in CoreZ J")
    triples = [
        (2 * x - y, x, y, 2 * y - x)
        for x in js
        for y in js
        if x < y and 2 * y - x in js
    ]
    for colors in product([(a, b), (c, ONE)], repeat=len(js)):
        limits = {j: (j * l, j * u) for j, (l, u) in zip(js, colors)}
        for w, x, y, z in triples:
            if (
                limits.get(w, (ZERO, abs(w)))[1] < limits[x][0]
                and limits[x][1] < limits[y][0]
                and limits[y][1] < limits[z][0]
            ):
                break
        else:
            raise VerificationError("Surviving CoreZ coloring found")


def verify_zeroE_chainT1(a: F, b: F, g1: F, g2: F, k: int, f1: int, b1: int) -> None:
    require(ZERO < a <= b < ONE, f"Invalid ZeroE-ChainT1 (a, b)=({a}, {b})")
    require(
        k >= 1 and 0 <= f1 <= k + 1 and 0 <= b1 <= k and f1 + b1 >= 1,
        f"Invalid ZeroE-ChainT1 counts (k={k}, f1={f1}, b1={b1})",
    )
    f0 = k + 1 - f1
    b0 = k - b1
    if f0 > 0 or b0 > 0:
        require(a >= F(1, 2) and b >= F(2, 3), "Free 3/2 edge requires a >= 1/2 and b >= 2/3")

    def L(g: F) -> F:
        return max(ONE / b, F(2) - a, (F(3) - 2 * g) / (F(2) - g))

    def H(g: F) -> F:
        return (F(3) + 2 * g) / (F(2) + g)

    if f1 > 0:
        require(ZERO < g1 < ONE, f"Invalid forward error threshold g1={g1}")
        require(L(g1) < H(g1), f"ZeroE-ChainT1 forward interval empty: L(g1)={L(g1)} >= H(g1)={H(g1)}")
    if b1 > 0:
        require(ZERO < g2 < ONE, f"Invalid backward error threshold g2={g2}")
        require(H(g2) > F(3, 2), f"ZeroE-ChainT1 backward upper bound <= 3/2: {H(g2)}")
        require(L(g2) < H(g2), f"ZeroE-ChainT1 backward interval empty: L(g2)={L(g2)} >= H(g2)={H(g2)}")
    if f1 > 0 and b1 == 0:
        require(L(g1) < F(3, 2), "ZeroE-ChainT1 forward L(g1) >= 3/2 when b1 = 0")
    if f1 > 0 and b1 > 0:
        require(L(g1) < H(g2), "ZeroE-ChainT1 L(g1) >= H(g2)")

    # Exact bidirectional interval overlap for rational closure:
    # product of forward hop intervals (L(g1), H(g1))^f1 * (3/2)^f0 overlaps
    # product of backward hop intervals (L(g2), H(g2))^b1 * (3/2)^b0.
    fwd_lo = (F(3, 2) ** f0) * ((L(g1) ** f1) if f1 > 0 else ONE)
    fwd_hi = (F(3, 2) ** f0) * ((H(g1) ** f1) if f1 > 0 else ONE)
    bwd_lo = (F(3, 2) ** b0) * ((L(g2) ** b1) if b1 > 0 else ONE)
    bwd_hi = (F(3, 2) ** b0) * ((H(g2) ** b1) if b1 > 0 else ONE)
    require(
        bwd_hi > fwd_lo and fwd_hi > bwd_lo,
        f"ZeroE-ChainT1 strict cycle closure failed: fwd=({fwd_lo},{fwd_hi}), bwd=({bwd_lo},{bwd_hi})",
    )


def pair_key(h: F, r: F, t: F):
    require(r != ZERO and ZERO <= h <= ONE and ZERO <= t <= ONE, f"Invalid pair_key ({h}, {r}, {t})")
    if h == ZERO or t == ZERO or r == ONE or max(h, t) == ONE:
        return max(h, t)
    return min((h, r, t), (t, ONE / r, h))


def joint_key(labels: tuple[F, ...], thresholds: list[F]):
    if ONE in thresholds:
        return ONE
    nz = [(a, t) for a, t in zip(labels, thresholds) if t]
    if len(nz) <= 1:
        return nz[0][1] if nz else ZERO
    if len(nz) == 2:
        (a, p), (b, q) = nz
        return pair_key(p, b / a, q)
    return ("T", min(tuple(sorted((a / b, t) for a, t in nz)) for b, _ in nz))


@lru_cache(None)
def orders(labels: tuple[F, ...]):
    out = []
    for order in permutations(labels):
        tests = []
        for x, y, z in combinations(order, 3):
            if x + z != 2 * y:
                continue
            w = 2 * x - y
            if (not w) or (w in order and order.index(w) < order.index(x)):
                break
            if w not in order:
                tests.append((w, x))
        else:
            out.append((order, tests))
    return out


def allowed(labels: tuple[F, ...], bounds: list[tuple[F, F]]) -> bool:
    low = {a: abs(a) * l for a, (l, h) in zip(labels, bounds)}
    high = {a: abs(a) * h for a, (l, h) in zip(labels, bounds)}
    for order, tests in orders(labels):
        if any(low[x] >= abs(w) for w, x in tests):
            continue
        if all(high[y] > low[x] for x, y in combinations(order, 2)):
            return True
    return False


def add_rect(c: Counter, r: F, i: tuple[F, F], j: tuple[F, F], w: int) -> None:
    for x, u in zip(i, (w, -w)):
        for y, v in zip(j, (1, -1)):
            c[pair_key(x, r, y)] += u * v


ARGS_KINDS = {
    "PairCycle",
    "OverlapGen",
    "Overlap",
    "Cell",
    "Glue",
    "Bridge",
    "Wings",
    "Rect",
    "Tri",
    "TriLow",
    "AP4",
    "Fork6",
    "Fork",
    "AP",
    "Back",
}

EXACT_KEYS_NO_Y = {
    "F1": {"kind", "U2"},
    "F2": {"kind", "s", "Up", "Um"},
    "F3a": {"kind", "t", "U3"},
    "r3Z": {"kind", "A", "K"},
    "CoreZ": {"kind", "a", "b", "c", "J"},
    "Band4AP": {"kind", "K", "a", "b"},
    "Path": {"kind", "l", "u", "x"},
}


def validate_row_keys(obj, require_y: bool = True) -> str:
    require(type(obj) is dict, f"Constraint entry must be a JSON object, got {type(obj).__name__}")
    require("kind" in obj and type(obj["kind"]) is str, "Constraint missing string 'kind'")
    k = obj["kind"]
    actual = set(obj.keys())
    y_set = {"y"} if require_y else set()
    if k in EXACT_KEYS_NO_Y:
        expected = EXACT_KEYS_NO_Y[k] | y_set
        require(actual == expected, f"Constraint {k} key mismatch: got {sorted(actual)}, expected {sorted(expected)}")
    elif k in ("ZeroE_ChainT1", "ZeroE-ChainT1"):
        opt1 = {"kind", "args"} | y_set
        opt2 = {"kind", "a", "b", "g1", "g2", "k", "f1", "b1"} | y_set
        require(
            actual == opt1 or actual == opt2,
            f"Constraint {k} key mismatch: got {sorted(actual)}, expected {sorted(opt1)} or {sorted(opt2)}",
        )
    elif k in ARGS_KINDS:
        expected = {"kind", "args"} | y_set
        require(actual == expected, f"Constraint {k} key mismatch: got {sorted(actual)}, expected {sorted(expected)}")
    else:
        raise VerificationError(f"Unknown constraint kind: {k!r}")
    return k


def expand(obj: dict, anchors: list[F], require_y: bool = False) -> tuple[Counter, F]:
    """Expand one validated constraint into sparse tail/pair/tensor coefficients and RHS bound."""
    k = validate_row_keys(obj, require_y=require_y)
    c: Counter = Counter()

    def params(names: str) -> list[F]:
        return [parse_rational(obj[name], f"{k}.{name}") for name in names.split()]

    def old(l: F, u: F = ONE) -> None:
        require(ZERO <= l < u <= ONE, f"{k} invalid interval ({l}, {u}]")
        c[l] += 1
        if u != ONE:
            c[("ge", u)] -= 1

    if k == "F1":
        (u,) = params("U2")
        old(F(1, 2), u)
        old(F(2, 3) * u)
        return c, ONE

    if k == "F2":
        s, u, v = params("s Up Um")
        require(s > ZERO, f"F2 requires s > 0, got {s}")
        for x, y in [(s, u), (ONE / s, v)]:
            old(ONE / (2 + x), y)
            old((2 + x) * y / (3 + 2 * x))
        return c, F(3)

    if k == "F3a":
        t, u = params("t U3")
        require(ONE < t < F(2), f"F3a requires 1 < t < 2, got {t}")
        old(t - 1)
        old(ONE / (1 + t), u)
        old((1 + t) * u / (1 + 2 * t))
        return c, F(2)

    if k == "r3Z":
        a = parse_strict_int(obj["A"], "r3Z.A")
        n = parse_strict_int(obj["K"], "r3Z.K")
        require(a >= 1 and 1 <= n <= 50 and (n - 1) // 2 < 2 * a, f"Invalid r3Z(A={a}, K={n})")
        old(ONE - F(1, a + n - 1))
        return c, F(extremal(n, 3), n)

    if k == "CoreZ":
        a, b, d = params("a b c")
        verify_core(a, b, d, obj["J"])
        old(a, b)
        old(d)
        return c, ONE - F(1, len(obj["J"]))

    if k == "Band4AP":
        n = parse_strict_int(obj["K"], "Band4AP.K")
        a, b = params("a b")
        require(4 <= n <= 30 and (n - 1) * b < n * a, f"Invalid Band4AP(K={n}, a={a}, b={b})")
        old(a, b)
        return c, F(extremal(n, 4), n)

    if k == "Path":
        l, u = params("l u")
        raw_x = obj["x"]
        require(type(raw_x) is list and len(raw_x) >= 2, "Path.x must be a list of length >= 2")
        xs = [parse_rational(v, "Path.x") for v in raw_x]
        require(F(3, 2) <= l <= u < F(5, 3) and xs[0] == ONE and xs[-1] == l, "Invalid Path endpoints")
        require(
            all(ZERO < x <= y and l * y <= u * x for x, y in zip(xs, xs[1:])),
            "Invalid Path step ratios",
        )
        m = 2 * len(xs) - 1
        c[2 - l] += m - 1
        c[ONE / l] += m + 1
        c[(2 * u - 3) / (2 - u)] += 2 * m
        return c, F(3 * m - 1)

    if k in ("ZeroE_ChainT1", "ZeroE-ChainT1"):
        if "args" in obj:
            raw_args = obj["args"]
            require(type(raw_args) is list and len(raw_args) == 7, f"{k} expects 7 args")
            a, b, g1, g2 = [parse_rational(v, f"{k}.arg") for v in raw_args[:4]]
            kk = parse_strict_int(raw_args[4], f"{k}.k")
            f1 = parse_strict_int(raw_args[5], f"{k}.f1")
            b1 = parse_strict_int(raw_args[6], f"{k}.b1")
        else:
            a, b, g1, g2 = params("a b g1 g2")
            kk = parse_strict_int(obj["k"], f"{k}.k")
            f1 = parse_strict_int(obj["f1"], f"{k}.f1")
            b1 = parse_strict_int(obj["b1"], f"{k}.b1")
        verify_zeroE_chainT1(a, b, g1, g2, kk, f1, b1)
        c[b] += kk + 1
        c[a] += kk
        if f1 > 0:
            c[g1] += f1
        if b1 > 0:
            c[g2] += b1
        return c, F(kk + f1 + b1)

    raw_args = obj["args"]
    require(type(raw_args) is list, f"{k}.args must be a list")
    args = [parse_rational(v, f"{k}.args") for v in raw_args]

    if k == "PairCycle":
        require(len(args) >= 5, "PairCycle requires at least 5 args")
        a, b = args[0], args[1]
        rs = args[2:]
        require(
            ZERO < a <= b < ONE and 3 <= len(rs) <= 201 and len(rs) % 2 == 1,
            "Invalid PairCycle parameters",
        )
        require(prod(rs[::2]) == prod(rs[1::2]), "PairCycle alternating product mismatch")
        for r in rs:
            require(ONE < r < F(2) and F(2) - r <= a and ONE / r <= b, f"Invalid PairCycle ratio {r}")
            c[pair_key(a, r, b)] -= 2
        kk = len(rs) // 2
        c[a] += 2 * kk
        c[b] += 2 * kk + 2
        return c, F(2 * kk)

    if k in ("OverlapGen", "Overlap"):
        require(len(args) == 5, f"{k} expects 5 args")
        l, h, v, u, n_q = args
        require(n_q.denominator == 1, f"{k} step count must be integer, got {n_q}")
        n = int(n_q)
        require(
            ONE < l < h < F(3) and ZERO < u <= v <= ONE and 1 <= n <= 100,
            f"Invalid {k} parameters",
        )
        e = max(F(2) - l, h - F(2))
        a = v / l
        q = u * l / (2 * l - ONE)
        require(e <= a < u, f"{k} ordering failed: e={e}, a={a}, u={u}")
        require((h / l) ** n >= l, f"{k} chain length too small: (h/l)^{n} < l")
        c[e] += 2 * n
        if v < ONE:
            c[v] -= 2 * n
        c[q] += 2 * n + 1
        c[a] += 2 * n + 1
        if u < ONE:
            c[u] -= 2 * n + 1
        return c, F(4 * n + 1)

    if k == "Cell":
        require(len(args) >= 10 and (len(args) - 1) % 3 == 0, "Invalid Cell arg count")
        sign_q = args[0]
        require(sign_q in (-ONE, ONE), f"Cell sign must be +1 or -1, got {sign_q}")
        sign = int(sign_q)
        labels = tuple(args[1::3])
        bins_c = list(zip(args[2::3], args[3::3]))
        require(3 <= len(labels) <= 5, f"Cell arity must be 3..5, got {len(labels)}")
        require(len(set(labels)) == len(labels) and all(labels), "Cell labels must be distinct and nonzero")
        require(all(ZERO <= lo < hi <= ONE for lo, hi in bins_c), "Cell bin endpoints invalid")
        require(sign == -1 or not allowed(labels, bins_c), "Cell sign=+1 on allowed box!")
        for bits in product((0, 1), repeat=len(labels)):
            t = [i[j] for i, j in zip(bins_c, bits)]
            c[joint_key(labels, t)] += sign * ((-1) ** sum(bits))
        return c, ZERO

    bins = edges(anchors)

    def choose(mask: F) -> list[tuple[F, F]]:
        require(mask.denominator == 1, f"{k} mask must be integer, got {mask}")
        m = int(mask)
        require(0 <= m < (1 << len(bins)), f"{k} mask out of range: {m}")
        return [i for j, i in enumerate(bins) if (m >> j) & 1]

    if k == "Glue":
        require(len(args) == 6, "Glue expects 6 args")
        a, b, p, q, sign, mask = args
        require(
            a != ZERO and b != ZERO and ZERO < p < ONE and ZERO < q < ONE and sign in (-ONE, ONE),
            "Invalid Glue parameters",
        )
        P = (p, ONE)
        Q = (q, ONE) if sign == ONE else (ZERO, q)
        add_rect(c, b / a, P, Q, 1)
        selected = set(choose(mask))
        for i in bins:
            if i in selected:
                add_rect(c, a, i, P, -1)
            else:
                add_rect(c, b, i, Q, -1)
        return c, ZERO

    if k == "Bridge":
        require(len(args) == 3, "Bridge expects 3 args")
        d, m, n = args
        require(d > ZERO, "Bridge requires d > 0")
        w, y, z = ONE - d, ONE + d, ONE + 2 * d
        chosen_m = choose(m)
        chosen_n = choose(n)
        for i in chosen_m:
            if w and i[0] < abs(w):
                add_rect(c, w, i, (i[0] / abs(w), ONE), -1)
            for j in chosen_n:
                if i[1] <= y * j[0]:
                    add_rect(c, y, i, j, 1)
        for j in chosen_n:
            add_rect(c, z / y, j, (ZERO, j[1] * y / z), -1)
        return c, ZERO

    if k == "Wings":
        require(len(args) == 3, "Wings expects 3 args")
        s, m, n = args
        require(s > ZERO, "Wings requires s > 0")
        for x, t in [(s, m), (ONE / s, n)]:
            y, z = F(2) + x, F(3) + 2 * x
            for i in choose(t):
                if i[0] * y < ONE:
                    add_rect(c, ONE / y, i, (i[0] * y, ONE), -1)
                add_rect(c, z / y, i, (i[1] * y / z, ONE), 1)
        return c, ONE

    def cond(l: F, h: F, r: F, p: F, w: int) -> None:
        require(ZERO <= l < h <= ONE and p >= ZERO and r != ZERO, f"{k} invalid cond({l},{h},{r},{p})")
        if p < ONE:
            c[pair_key(l, r, p)] += w
            c[pair_key(h, r, p)] -= w

    if k == "Rect":
        require(len(args) == 5, "Rect expects 5 args")
        r, l, h, p, q = args
        require(ZERO <= l < h <= ONE and ZERO <= p < q <= ONE and r != ZERO, "Invalid Rect parameters")
        for s, w in [(l, -1), (h, 1)]:
            c[pair_key(s, r, p)] += w
            c[pair_key(s, r, q)] -= w
        return c, ZERO

    if k == "Tri":
        require(len(args) == 5, "Tri expects 5 args")
        a, b, p, q, mask = args
        require(a != ZERO and b != ZERO and ZERO < p < ONE and ZERO < q < ONE, "Invalid Tri parameters")
        require(mask.denominator == 1 and 0 <= int(mask) < (1 << len(bins)), "Tri mask out of range")
        m_int = int(mask)
        c[pair_key(p, b / a, q)] += 1
        for i, (l, h) in enumerate(bins):
            r, t = (a, p) if (m_int >> i) & 1 else (b, q)
            cond(l, h, r, t, -1)
        return c, ZERO

    if k == "TriLow":
        require(len(args) == 5, "TriLow expects 5 args")
        a, b, p, q, mask = args
        require(a != ZERO and b != ZERO and ZERO < p < ONE and ZERO < q < ONE, "Invalid TriLow parameters")
        require(mask.denominator == 1 and 0 <= int(mask) < (1 << len(bins)), "TriLow mask out of range")
        m_int = int(mask)
        c[pair_key(p, b / a, q)] -= 1
        for i, (l, h) in enumerate(bins):
            if (m_int >> i) & 1:
                cond(l, h, a, p, 1)
                cond(l, h, b, q, 1)
                c[l] -= 1
                if h < ONE:
                    c[h] += 1
        return c, ZERO

    if k == "AP4":
        require(len(args) == 7, "AP4 expects 7 args")
        lo, h, x, d, tw, v, u = args
        require(
            ZERO <= lo < h <= ONE and x != ZERO and d != ZERO and ZERO < v <= ONE and ZERO < u <= ONE,
            "Invalid AP4 parameters",
        )
        w, y, z = x - d, x + d, x + 2 * d
        require(y != ZERO and z != ZERO, "AP4 degenerate y or z = 0")
        if w == ZERO:
            require(tw == ZERO, f"AP4 with w=0 requires tw=0, got {tw}")
            lo_x = ZERO
        else:
            require(ZERO < tw <= ONE, f"AP4 with w!=0 requires 0 < tw <= 1, got {tw}")
            lo_x = tw * abs(w / x)
        lo_y = v * abs(x / y)
        lo_z = u * abs(y / z)
        require(ZERO <= lo_x < v <= ONE, "AP4 invalid lo_x < v <= 1")
        require(ZERO <= lo_y < u <= ONE, "AP4 invalid lo_y < u <= 1")
        require(ZERO <= lo_z, "AP4 invalid lo_z")
        if w != ZERO and tw < ONE:
            cond(lo, h, w, tw, -1)
        cond(lo, h, x, lo_x, 1)
        cond(lo, h, x, v, -1)
        cond(lo, h, y, lo_y, 1)
        cond(lo, h, y, u, -1)
        cond(lo, h, z, lo_z, 1)
        cond(lo, h, ONE, ZERO, -2)
        return c, ZERO

    if k == "Fork6":
        require(len(args) == 8, "Fork6 expects 8 args")
        lo, h, a, d, ta, td, v, u = args
        require(
            ZERO <= lo < h <= ONE and a != ZERO and d != ZERO and a != d,
            "Invalid Fork6 pivots",
        )
        require(
            ZERO < ta <= ONE and ZERO < td <= ONE and ZERO < v <= ONE and ZERO < u <= ONE,
            "Invalid Fork6 caps",
        )
        p1, p2, q1, q2 = 2 * a - d, 3 * a - 2 * d, 2 * d - a, 3 * d - 2 * a
        require(p1 != ZERO and p2 != ZERO and q1 != ZERO and q2 != ZERO, "Fork6 degenerate step = 0")
        lo_p1, lo_p2 = ta * abs(a / p1), v * abs(p1 / p2)
        lo_q1, lo_q2 = td * abs(d / q1), u * abs(q1 / q2)
        require(ZERO <= lo_p1 < v <= ONE and ZERO <= lo_q1 < u <= ONE, "Fork6 invalid threshold ordering")
        if ta < ONE:
            cond(lo, h, a, ta, -1)
        cond(lo, h, p1, lo_p1, 1)
        cond(lo, h, p1, v, -1)
        cond(lo, h, p2, lo_p2, 1)
        if td < ONE:
            cond(lo, h, d, td, -1)
        cond(lo, h, q1, lo_q1, 1)
        cond(lo, h, q1, u, -1)
        cond(lo, h, q2, lo_q2, 1)
        cond(lo, h, ONE, ZERO, -3)
        return c, ZERO

    require(len(args) == 6, f"{k} expects 6 args")
    l, h, x, d, v, u = args
    require(
        ZERO <= l < h <= ONE and x != ZERO and d != ZERO and ZERO < v <= ONE and ZERO < u <= ONE,
        f"Invalid {k} parameters",
    )

    def tail(r: F, t: F, w: int = 1) -> None:
        cond(l, h, r, t, w)

    def interval(r: F, s: F, t: F) -> None:
        require(ZERO <= s < t <= ONE, f"{k} invalid interval ({s}, {t}]")
        tail(r, s)
        tail(r, t, -1)

    def cap(r: F) -> F:
        return h if r == ONE else ONE

    if k == "Fork":
        require(x * d < ZERO, "Fork requires opposite-sign pivots x*d < 0")
        for a_, b_, t_ in [(x, d, v), (d, x, u)]:
            y, z = 2 * a_ - b_, 3 * a_ - 2 * b_
            interval(y, cap(a_) * abs(a_ / y), t_)
            tail(z, t_ * abs(y / z))
        tail(ONE, ZERO, -3)
        return c, ZERO

    if k == "AP":
        w, y, z = x - d, x + d, x + 2 * d
        require(x * d > ZERO, "AP requires x*d > 0")
        interval(x, cap(w) * abs(w / x), v)
        interval(y, v * abs(x / y), u)
        tail(z, u * abs(y / z))
        tail(ONE, ZERO, -2)
        return c, ZERO

    if k == "Back":
        w, y, z = x - d, x + d, x + 2 * d
        require(x * d > ZERO and w != ZERO and x == ONE and v == h and l > ZERO, "Invalid Back parameters")
        tail(w, l / abs(w), -1)
        interval(y, v * abs(x / y), u)
        tail(z, u * abs(y / z))
        tail(ONE, ZERO, -1)
        return c, ZERO

    raise VerificationError(f"Unknown constraint kind: {k!r}")


def parse_anchors(obj: dict) -> list[F]:
    raw = obj["anchors"]
    require(type(raw) is list, "'anchors' must be a JSON list")
    a = [parse_rational(v, "anchor") for v in raw]
    require(sorted(set(a)) == a and all(ZERO < p < ONE for p in a), "Anchors must be strictly increasing in (0, 1)")
    return a


def verify_cert(cert) -> dict:
    """Strictly verify an exact rational multi-scale dual certificate dict."""
    require(type(cert) is dict, "Certificate root must be a JSON object")
    expected_top = {"bound", "anchors", "constraints"}
    actual_top = set(cert.keys())
    require(
        actual_top == expected_top,
        f"Certificate top-level keys mismatch: got {sorted(actual_top)}, expected {sorted(expected_top)}",
    )
    claimed = parse_rational(cert["bound"], "bound")
    anchors = parse_anchors(cert)
    raw_constraints = cert["constraints"]
    require(type(raw_constraints) is list and len(raw_constraints) > 0, "'constraints' must be a non-empty list")

    sums: Counter = Counter()
    penalty = ZERO
    counts: Counter = Counter()
    pts = {ZERO, ONE}
    for item in raw_constraints:
        k = validate_row_keys(item, require_y=True)
        y = parse_rational(item["y"], f"{k}.y")
        require(y > ZERO, f"Non-positive dual multiplier y={y} on {k}")
        counts[k] += 1
        row, b = expand(item, anchors, require_y=True)
        penalty += y * b
        for key, w in row.items():
            if not w:
                continue
            sums[key] += y * w
            if type(key) is F:
                pts.add(key)
            elif key[0] == "ge":
                pts.add(key[1])
            elif key[0] == "T":
                pts.update(t for _, t in key[1])
            else:
                pts.update((key[0], key[2]))

    for key, w in list(sums.items()):
        if type(key) is F or key[0] == "ge":
            continue
        require(w == ZERO, f"Uncancelled pair/tensor variable {key} with residual coeff {w}")

    total = sums[ZERO] - penalty
    checks = []
    prev = ZERO
    spts = sorted(pts)
    for p in spts[1:]:
        require(prev < p <= ONE, f"Invalid breakpoint ordering: {prev} vs {p}")
        checks.append((F(2) / p + total, f"open ({prev}, {p})"))
        total += sums[("ge", p)]
        checks.append((F(2) / p + total, f"point {p}"))
        total += sums[p]
        prev = p

    value, region = min(checks, key=lambda pair_: pair_[0])
    require(value == claimed, f"Verified bound {value} != claimed bound {claimed}")
    return {
        "exact_bound": f"{value.numerator}/{value.denominator}",
        "trunc_10": trunc_decimal(value, 10),
        "trunc_12": trunc_decimal(value, 12),
        "anchors": len(anchors),
        "constraints": len(raw_constraints),
        "breakpoints_incl_zero": len(spts),
        "positive_breakpoints": len(spts) - 1,
        "first_worst": region,
        "counts": dict(counts),
        "_exact": value,
    }


# ---------------------------------------------------------------------------
# Tier 1: Direct exact verification of promoted Lean `uncondCertR5`
# ---------------------------------------------------------------------------

def verify_lean_uncond_cert() -> dict:
    """Parse and independently verify `uncondCertR5_items` and `uncondCertR5_fbps` from RankGrowth.lean."""
    require(LEAN_RANK.is_file(), f"Missing promoted Lean file: {LEAN_RANK}")
    text = LEAN_RANK.read_text(encoding="utf-8")

    m_items = re.search(r"def uncondCertR5_items : List UItem := \[(.*?)\n\]", text, flags=re.S)
    m_fbps = re.search(r"def uncondCertR5_fbps : List FFrac := \[(.*?)\n\]", text, flags=re.S)
    require(m_items is not None and m_fbps is not None, "Could not parse uncondCertR5 from RankGrowth.lean")

    re_f3a = re.compile(
        r"\.f3a\s+(\d+)\s+(\d+)\s+⟨(\d+),\s*(\d+)⟩\s+⟨(\d+),\s*(\d+)⟩\s+⟨(\d+),\s*(\d+)⟩\s+⟨(\d+),\s*(\d+)⟩\s+(\d+)"
    )
    re_ch = re.compile(
        r"\.chainT1\s+⟨(\d+),\s*(\d+)⟩\s+⟨(\d+),\s*(\d+)⟩\s+⟨(\d+),\s*(\d+)⟩\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)"
    )

    items = []
    for raw_line in m_items.group(1).splitlines():
        line = raw_line.strip().rstrip(",")
        if not line:
            continue
        mf = re_f3a.fullmatch(line)
        mc = re_ch.fullmatch(line)
        if mf:
            g = [int(x) for x in mf.groups()]
            items.append(("f3a", g[0], g[1], F(g[2], g[3]), F(g[4], g[5]), F(g[6], g[7]), F(g[8], g[9]), g[10]))
        elif mc:
            g = [int(x) for x in mc.groups()]
            items.append(("chainT1", F(g[0], g[1]), F(g[2], g[3]), F(g[4], g[5]), g[6], g[7], g[8], g[9]))
        else:
            raise VerificationError(f"Unparsed uncondCertR5_items line: {line!r}")

    fbps = [F(int(a), int(b)) for a, b in re.findall(r"⟨(\d+),\s*(\d+)⟩", m_fbps.group(1))]
    require(len(items) == 28, f"Expected 28 uncondCertR5 items, got {len(items)}")
    require(len(fbps) == 71 and fbps[-1] == ONE, f"Expected 71 positive breakpoints ending at 1, got {len(fbps)}")
    require(
        ZERO < fbps[0] and all(a < b for a, b in zip(fbps, fbps[1:])),
        "fbps not strictly increasing in (0, 1]",
    )

    D = 2000
    VNum = 12479
    pen_num = 0
    f3a_cnt = 0
    ch_cnt = 0
    terms_list = []

    def hop_ok(a: F, b: F, u: F, P: int, Q: int) -> None:
        require(Q < P < 2 * Q, f"ChainT1 hop ratio out of (1, 2): {P}/{Q}")
        require(F(Q, P) < b, f"ChainT1 hop Q/P >= b: {F(Q,P)} vs {b}")
        require(F(2 * Q - P, Q) < a, f"ChainT1 hop (2Q-P)/Q >= a")
        require(abs(3 * Q - 2 * P) < u * (2 * Q - P), "ChainT1 hop |3Q-2P| >= u*(2Q-P)")

    for it in items:
        if it[0] == "f3a":
            f3a_cnt += 1
            _, p, q, U3, r2, f3, f4, yNum = it
            require(0 < q < p < 2 * q, f"Invalid F3a (p, q)=({p}, {q})")
            require(ZERO < U3 <= ONE and ZERO < r2 < ONE and ZERO < f3 < U3 and ZERO < f4 < ONE, "Invalid F3a cuts")
            require(F(p - q, q) <= r2, "F3a r2 < p/q - 1")
            require(F(q, p + q) < f3, "F3a f3 <= q/(p+q)")
            require(U3 * F(p + q, 2 * p + q) < f4, "F3a f4 <= U3*(p+q)/(2p+q)")
            pen_num += 2 * yNum
            terms_list.append((yNum, [(1, r2, ONE, True), (1, f3, U3, U3 == ONE), (1, f4, ONE, True)]))
        else:
            ch_cnt += 1
            _, a, b, u, k, m, n, yNum = it
            require(ZERO < a <= b < ONE and ZERO < u < ONE and k >= 1 and 0 < n < m, "Invalid ChainT1 params")
            # Must verify BOTH powers (m/n)^k and (m/n)^(k+1)!
            hop_ok(a, b, u, m ** k, n ** k)
            hop_ok(a, b, u, m ** (k + 1), n ** (k + 1))
            pen_num += (3 * k + 1) * yNum
            terms_list.append((yNum, [(k, a, ONE, True), (k + 1, b, ONE, True), (2 * k + 1, u, ONE, True)]))

    require(f3a_cnt == 23 and ch_cnt == 5, f"Expected 23 F3a + 5 ChainT1, got {f3a_cnt} + {ch_cnt}")
    require(pen_num == 9576, f"Expected penNum=9576, got {pen_num}")

    def eval_terms(x: F) -> F:
        s = ZERO
        for yNum, tlist in terms_list:
            sub = 0
            for w, lo, hi, hi_inc in tlist:
                if x > lo and (x <= hi if hi_inc else x < hi):
                    sub += w
            s += F(yNum * sub, D)
        return s

    # Verify piecewise-constant open intervals and exact points across all 71 breakpoints
    all_pts = [ZERO] + fbps
    min_lhs = None
    for l, u in zip(all_pts[:-1], all_pts[1:]):
        for _, tlist in terms_list:
            for _, lo, hi, _ in tlist:
                ok = (lo <= l and u <= hi) or (u <= lo) or (hi <= l)
                require(ok, f"Open interval ({l}, {u}) split by term ({lo}, {hi})")
        mid = (l + u) / 2
        val_open = F(2) * (ONE / u - ONE) + eval_terms(mid)
        val_pt = F(2) * (ONE / u - ONE) + eval_terms(u)
        require(val_open >= F(VNum, D), f"Lean cert failed on open ({l}, {u}): {val_open} < {F(VNum, D)}")
        require(val_pt >= F(VNum, D), f"Lean cert failed at point {u}: {val_pt} < {F(VNum, D)}")
        for v in (val_open, val_pt):
            if min_lhs is None or v < min_lhs:
                min_lhs = v

    bound = F(2) + F(VNum - pen_num, D)
    require(bound == F(6903, 2000), f"Expected 6903/2000, got {bound}")
    require((bound - F(2)) ** 2 > F(2), "6903/2000 did not strictly exceed 2 + sqrt(2)")
    return {
        "items": len(items),
        "f3a": f3a_cnt,
        "chainT1": ch_cnt,
        "positive_breakpoints": len(fbps),
        "D": D,
        "VNum": VNum,
        "penNum": pen_num,
        "exact_bound": f"{bound.numerator}/{bound.denominator}",
        "trunc_10": trunc_decimal(bound, 10),
    }


# ---------------------------------------------------------------------------
# Dual-support vs primal-pool audit & Continuum ceiling diagnostics
# ---------------------------------------------------------------------------

def verify_dual_vs_primal_10(cert10_res: dict) -> dict:
    primal10 = strict_loads((DEEP_A / "attempt_10_primal.json").read_text(encoding="utf-8"))
    cert10 = strict_loads((DEEP_A / "attempt_10_cert.json").read_text(encoding="utf-8"))
    require(
        parse_rational(primal10["value"], "primal10.value") == cert10_res["_exact"],
        "attempt_10 primal value != dual value",
    )
    dual_counts = cert10_res["counts"]
    primal_counts = Counter(r["kind"] for r in primal10["rows"])
    # Explicitly verify dual support vs primal pool distinction:
    for absent in ("Glue", "Bridge", "Wings", "PairCycle"):
        require(dual_counts.get(absent, 0) == 0, f"Unexpected positive {absent} in attempt_10_cert")
        require(primal_counts.get(absent, 0) > 0, f"Expected {absent} in attempt_10_primal pool")
    cell_arities = Counter(
        (len(r["args"]) - 1) // 3 for r in cert10["constraints"] if r["kind"] == "Cell"
    )
    require(cell_arities == {4: 267, 5: 535}, f"Unexpected #10 dual Cell arities: {dict(cell_arities)}")
    return {
        "primal_rows": len(primal10["rows"]),
        "dual_rows": cert10_res["constraints"],
        "dual_cell_arities": dict(cell_arities),
        "primal_only_families": {k: primal_counts[k] for k in ("Glue", "Bridge", "Wings", "PairCycle")},
    }


def eval_on_ceiling_joint(data: dict, row: dict, anchors: list[F]) -> F:
    """Evaluate a constraint's LHS - RHS directly on a ceiling witness's exact atoms + joint table."""
    atoms = [(parse_rational(t, "atom.t"), parse_rational(w, "atom.w")) for t, w in data["atoms"]]
    joint = {}
    for h_s, r_s, t_s, w_s in data["joint"]:
        h, r, t, w = map(parse_rational, (h_s, r_s, t_s, w_s))
        joint[pair_key(h, r, t)] = w

    def tail(x: F) -> F:
        return sum((w for p, w in atoms if p > x), ZERO)

    def val(key) -> F:
        if type(key) is F:
            return tail(key)
        if key[0] == "ge":
            return sum((w for p, w in atoms if p >= key[1]), ZERO)
        require(key in joint, f"Joint key {key} missing from ceiling witness")
        return joint[key]

    coeffs, rhs = expand(row, anchors, require_y=False)
    lhs = sum((w * val(k) for k, w in coeffs.items() if w), ZERO)
    return lhs - rhs


def verify_ceiling_diagnostics() -> dict:
    # 1. attempt_8_ceiling.json (27 atoms, refuted by marginal AP4)
    c8 = strict_loads((DEEP_A / "attempt_8_ceiling.json").read_text(encoding="utf-8"))
    atoms8 = [(parse_rational(t, "c8.t"), parse_rational(w, "c8.w")) for t, w in c8["atoms"]]
    require(len(atoms8) == 27, f"Expected 27 atoms in attempt_8_ceiling, got {len(atoms8)}")
    require(sum((w for _, w in atoms8), ZERO) == ONE, "attempt_8_ceiling weights do not sum to 1")
    cost8 = sum((F(2) * w / t for t, w in atoms8), ZERO)
    require(cost8 == parse_rational(c8["value"], "c8.value"), "attempt_8_ceiling cost mismatch")
    require(cost8 == F(134327972226455567691212568197, 35887733785257199578705772800), "c8 exact value changed")
    ap4_c8 = dict(kind="AP4", args=["0", "1", "1", "62/55", "1", "15/22", "11/17"])
    ex_c8 = eval_on_ceiling_joint(c8, ap4_c8, [])
    require(
        ex_c8 == F(2263285213525779877129, 72824135116187499145101) and ex_c8 > ZERO,
        f"attempt_8_ceiling marginal AP4 refutation mismatch: {ex_c8}",
    )

    # 2. attempt_10_ceiling.json (29 atoms, unadjusted CoreZ 2/3 above 1/2 + out-of-pool refutations)
    c10 = strict_loads((DEEP_A / "attempt_10_ceiling.json").read_text(encoding="utf-8"))
    atoms10 = [(parse_rational(t, "c10.t"), parse_rational(w, "c10.w")) for t, w in c10["atoms"]]
    require(len(atoms10) == 29, f"Expected 29 atoms in attempt_10_ceiling, got {len(atoms10)}")
    require(sum((w for _, w in atoms10), ZERO) == ONE, "attempt_10_ceiling weights do not sum to 1")
    cost10 = sum((F(2) * w / t for t, w in atoms10), ZERO)
    require(cost10 == parse_rational(c10["value"], "c10.value"), "attempt_10_ceiling cost mismatch")
    require(cost10 == F(6569458678741692371389, 1737900126219389932800), "c10 exact value changed")

    # Unadjusted CoreZ envelope check (no +1/12 adjustment):
    #   a <= 4142/10000: cap = 4/5 (min_core = 5)
    #   4142/10000 < a <= 1/2: cap = 3/4 (4-element core)
    #   a > 1/2: UNADJUSTED cap = 2/3 (3-element core)
    min_slack_le_sqrt2m1 = None
    min_slack_mid = None
    min_slack_gt_half = None
    for i, (a, _) in enumerate(atoms10):
        b = a * (3 + 2 * a) / (2 + a)
        B = sum((w for p, w in atoms10[i:] if p < b or p * p + p > ONE), ZERO)
        if a <= F(4142, 10000):
            slack = F(4, 5) - B
            require(slack >= ZERO, f"CoreZ(4/5) failed at a={a}: slack={slack}")
            min_slack_le_sqrt2m1 = slack if min_slack_le_sqrt2m1 is None else min(min_slack_le_sqrt2m1, slack)
        elif a <= F(1, 2):
            slack = F(3, 4) - B
            require(slack >= ZERO, f"CoreZ(3/4) failed at a={a}: slack={slack}")
            min_slack_mid = slack if min_slack_mid is None else min(min_slack_mid, slack)
        else:
            slack = F(2, 3) - B
            require(slack >= ZERO, f"Unadjusted CoreZ(2/3) failed above 1/2 at a={a}: slack={slack}")
            min_slack_gt_half = slack if min_slack_gt_half is None else min(min_slack_gt_half, slack)

    # Explicit out-of-pool Overlap refutation on attempt_10_ceiling:
    ov_row = dict(kind="Overlap", args=["107/50", "2199/1000", "11/16", "11/17", 28])
    ex_ov = eval_on_ceiling_joint(c10, ov_row, [])
    require(
        ex_ov == F(41415541535772275, 137928581445983328) and ex_ov > ZERO,
        f"attempt_10_ceiling Overlap refutation mismatch: {ex_ov}",
    )

    # Explicit peak conditional out-of-pool refutations (AP4, Fork6, Tri, TriLow) on attempt_10_ceiling:
    ex_ap4 = eval_on_ceiling_joint(
        c10, dict(kind="AP4", args=["5/6", "1", "4/11", "5/11", "1", "1", "1"]), []
    )
    require(ex_ap4 == F(12233196437633061437, 53638892784549072000) and ex_ap4 > ZERO, "c10 AP4 refutation mismatch")

    ex_f6 = eval_on_ceiling_joint(
        c10, dict(kind="Fork6", args=["5/6", "1", "-3/5", "3/5", "1", "1", "1", "2/3"]), []
    )
    require(ex_f6 == F(16393651197074717519, 241375017530470824000) and ex_f6 > ZERO, "c10 Fork6 refutation mismatch")

    tri_anchors = [
        F(s) for s in (
            "1/200 1/100 2/11 2/7 7/23 7/22 1/3 711/2000 4/11 3/8 8/21 2/5 5/12 3/7 4/9 1/2 "
            "5/9 4/7 3/5 23/38 11/18 8/13 13/21 5/8 12/19 7/11 9/14 2/3 15/22 5/7 3/4 13/17 4/5 17/21 5/6"
        ).split()
    ]
    ex_tri = eval_on_ceiling_joint(
        c10, dict(kind="Tri", args=["1/2", "7/11", "17/21", "9/14", 34420834304]), tri_anchors
    )
    require(ex_tri == F(15914258440213615, 68964290722991664) and ex_tri > ZERO, "c10 Tri refutation mismatch")

    tl_anchors = [F(s) for s in "2/7 7/23 1/3 3/7 4/5 17/21 5/6".split()]
    ex_tl = eval_on_ceiling_joint(
        c10, dict(kind="TriLow", args=["-13/7", "-6/7", "6/13", "7/11", 24]), tl_anchors
    )
    require(ex_tl == F(385648424684476721, 1532539793844259200) and ex_tl > ZERO, "c10 TriLow refutation mismatch")

    return {
        "attempt_8_ceiling_trunc10": trunc_decimal(cost8, 10),
        "attempt_8_marginal_AP4_excess_trunc10": trunc_decimal(ex_c8, 10),
        "attempt_10_ceiling_trunc10": trunc_decimal(cost10, 10),
        "attempt_10_coreZ_min_slack_gt_half_trunc10": trunc_decimal(min_slack_gt_half, 10),
        "attempt_10_overlap_excess_trunc10": trunc_decimal(ex_ov, 10),
        "attempt_10_AP4_excess_trunc10": trunc_decimal(ex_ap4, 10),
        "attempt_10_Fork6_excess_trunc10": trunc_decimal(ex_f6, 10),
        "attempt_10_Tri_excess_trunc10": trunc_decimal(ex_tri, 10),
        "attempt_10_TriLow_excess_trunc10": trunc_decimal(ex_tl, 10),
    }


def verify_legacy_baseline_rounding() -> dict:
    """
    Document and verify an embedded copy of `verify_195_bound.py`'s 36-constraint
    certificate (exact fraction 153022839807172747/44716997325000000,
    70 breakpoints incl. 0 and 1, downward truncation 3.4220285117 < 3.422028512).
    """
    raw = [
        dict(kind="F1", U2="1", y="12607/15625"),
        dict(kind="F2", s="1", Up="13/20", Um="13/20", y="3663/100000"),
        dict(kind="F2", s="1", Up="1", Um="1", y="2381/100000"),
        dict(kind="F2", s="5/4", Up="13/20", Um="13/20", y="11387/1000000"),
        dict(kind="F2", s="5/4", Up="1", Um="13/20", y="21779/500000"),
        dict(kind="F2", s="5/4", Up="1", Um="1", y="19893/200000"),
        dict(kind="F2", s="3/2", Up="1", Um="13/20", y="20619/1000000"),
        dict(kind="F2", s="7/4", Up="13/20", Um="1", y="3663/250000"),
        dict(kind="F3a", t="21/20", U3="1", y="1/10"),
        dict(kind="F3a", t="11/10", U3="11/20", y="12823/200000"),
        dict(kind="F3a", t="11/10", U3="1", y="7177/200000"),
        dict(kind="F3a", t="23/20", U3="11/20", y="19463/250000"),
        dict(kind="F3a", t="23/20", U3="1", y="5537/250000"),
        dict(kind="F3a", t="6/5", U3="1", y="1/10"),
        dict(kind="F3a", t="5/4", U3="1", y="1/10"),
        dict(kind="F3a", t="13/10", U3="11/20", y="907/40000"),
        dict(kind="F3a", t="13/10", U3="1", y="3093/40000"),
        dict(kind="F3a", t="27/20", U3="11/20", y="11053/1000000"),
        dict(kind="F3a", t="27/20", U3="3/5", y="91741/1000000"),
        dict(kind="F3a", t="27/20", U3="13/20", y="699/62500"),
        dict(kind="F3a", t="7/5", U3="11/20", y="32237/1000000"),
        dict(kind="F3a", t="7/5", U3="13/20", y="13639/500000"),
        dict(kind="F3a", t="7/5", U3="1", y="8097/200000"),
        dict(kind="F3a", t="99/70", U3="13/20", y="3487/500000"),
        dict(kind="F3a", t="99/70", U3="1", y="4931/1000000"),
        dict(kind="F3a", t="41/29", U3="11/20", y="83/20000"),
        dict(kind="F3a", t="41/29", U3="13/20", y="153/250000"),
        dict(kind="r3Z", A=5, K=19, y="3367/200000"),
        dict(kind="r3Z", A=6, K=23, y="16931/1000000"),
        dict(kind="r3Z", A=8, K=29, y="2381/250000"),
        dict(kind="r3Z", A=9, K=35, y="2533/500000"),
        dict(kind="r3Z", A=10, K=39, y="1493/200000"),
        dict(kind="r3Z", A=12, K=47, y="877/500000"),
        dict(kind="r3Z", A=13, K=49, y="273/500000"),
        dict(kind="r3Z", A=13, K=50, y="32787/1000000"),
        dict(kind="CoreZ", a="17/50", b="43/100", c="19/20", J=[3, 4, 5, 6, 8, 9, 10, 11, 13, 14], y="6989/500000"),
    ]
    exact_expected = F(153022839807172747, 44716997325000000)
    res = verify_cert(
        dict(
            bound=f"{exact_expected.numerator}/{exact_expected.denominator}",
            anchors=[],
            constraints=raw,
        )
    )
    require(res["breakpoints_incl_zero"] == 70, f"Expected 70 breakpoints, got {res['breakpoints_incl_zero']}")
    require(res["trunc_10"] == "3.4220285117", f"Unexpected trunc_10: {res['trunc_10']}")
    require(exact_expected < F(3422028512, 1000000000), "Expected strict inequality below rounded 3.422028512")
    return {
        "exact_bound": res["exact_bound"],
        "trunc_10": res["trunc_10"],
        "breakpoints_incl_zero": res["breakpoints_incl_zero"],
    }


# ---------------------------------------------------------------------------
# Planted positive and negative controls (17 negative controls)
# ---------------------------------------------------------------------------

def run_planted_controls() -> int:
    def must_reject(label: str, fn, *args) -> None:
        try:
            fn(*args)
        except VerificationError:
            return
        raise VerificationError(f"Planted negative control {label!r} unexpectedly PASSED!")

    g = [F(1, 3), F(2, 3)]
    forb = [1, 1, 0, 1, 2, "1/2", 1, 3, "2/3", 1]
    R32 = F(3, 2)
    s_pc = R32 * F(22, 21)
    r_pc = (R32 ** 10) / (s_pc ** 8)

    # Positive controls
    c_w0, b_w0 = expand(dict(kind="AP4", args=["5/6", "1", "1/2", "1/2", "0", "1", "1"]), [F(5, 6)])
    require(b_w0 == ZERO and c_w0[pair_key(F(5, 6), F(3, 2), F(2, 3))] == 1, "AP4 w=0 positive control failed")
    c_ov, b_ov = expand(dict(kind="OverlapGen", args=["107/50", "2199/1000", "11/16", "11/17", 28]), [])
    require(b_ov == F(113) and c_ov[F(199, 1000)] == 56, "OverlapGen positive control failed")
    c_pc, b_pc = expand(dict(kind="PairCycle", args=["1/2", "2/3"] + [R32, s_pc] * 8 + [R32, r_pc, R32]), [])
    require(b_pc == F(18) and len(c_pc) > 0, "PairCycle positive control failed")
    c_ze, b_ze = expand(dict(kind="ZeroE-ChainT1", args=["1/2", "2/3", "1/3", "1/3", 9, 0, 9]), [])
    require(c_ze == {F(2, 3): 10, F(1, 2): 9, F(1, 3): 9} and b_ze == 18, "ZeroE-ChainT1 positive control failed")
    simple = dict(bound="3", anchors=[], constraints=[dict(kind="F1", U2="1", y="1")])
    require(verify_cert(simple)["exact_bound"] == "3/1", "Simple F1=3 positive control failed")

    # 17 Planted negative controls (all MUST raise VerificationError)
    neg_cases = [
        ("dup_top_key", strict_loads, '{"bound":"3","bound":"3","anchors":[],"constraints":[]}'),
        ("dup_row_key", strict_loads, '{"bound":"3","anchors":[],"constraints":[{"kind":"F1","U2":"1","y":"1","y":"2"}]}'),
        ("unknown_top_key", verify_cert, dict(simple, extra="oops")),
        ("unknown_row_key", verify_cert, dict(simple, constraints=[dict(kind="F1", U2="1", y="1", extra="bad")])),
        ("float_literal", strict_loads, '{"bound":3.0,"anchors":[],"constraints":[]}'),
        ("nan_literal", strict_loads, '{"bound":NaN,"anchors":[],"constraints":[]}'),
        ("zero_weight", verify_cert, dict(simple, constraints=[dict(kind="F1", U2="1", y="0")])),
        ("neg_weight", verify_cert, dict(simple, constraints=[dict(kind="F1", U2="1", y="-1")])),
        ("inflated_bound", verify_cert, dict(simple, bound="3000000000000000001/1000000000000000000")),
        ("uncancelled_pair", verify_cert, dict(simple, constraints=[dict(kind="Cell", args=forb, y="1")])),
        ("ap4_w0_nonzero_tw", expand, dict(kind="AP4", args=["1/4", "1/3", "1/2", "1/2", "1/2", "1", "1"]), g),
        ("fork6_eq_pivots", expand, dict(kind="Fork6", args=["1/2", "2/3", "1", "1", "1/2", "1/2", "1", "1"]), g),
        ("cell_allowed_pos", expand, dict(kind="Cell", args=forb[:-2] + [0, 1]), g),
        ("overlap_short_n27", expand, dict(kind="OverlapGen", args=["107/50", "2199/1000", "11/16", "11/17", 27]), []),
        ("zeroe_L_ge_H", expand, dict(kind="ZeroE_ChainT1", a="2/5", b="5/8", g1="1/10", g2="9/10", k=16, f1=17, b1=16), []),
        ("paircycle_bad_prod", expand, dict(kind="PairCycle", args=["1/2", "2/3"] + [R32, s_pc] * 9 + [R32]), []),
        ("band4ap_tight_fail", expand, dict(kind="Band4AP", K=30, a="29/30", b="1"), g),
    ]
    for label, fn, *fn_args in neg_cases:
        must_reject(label, fn, *fn_args)
    return len(neg_cases)


def run_self_test() -> None:
    n_neg = run_planted_controls()
    print(f"[OK] Planted controls passed ({n_neg} negative controls rejected)")

    lean_res = verify_lean_uncond_cert()
    print(
        f"[OK] Tier 1 Lean uncondCertR5 verified directly from RankGrowth.lean: "
        f"{lean_res['exact_bound']} = {lean_res['trunc_10']} "
        f"({lean_res['f3a']} F3a + {lean_res['chainT1']} ChainT1, {lean_res['positive_breakpoints']} pos bps)"
    )

    # Tier 2 multi-scale LP certificates
    targets = [
        (
            "cert_multiscale_b_r5.json",
            "3.7386045480",
            45,
            79794,
            982,
            "open (0, 1/400)",
        ),
        (
            "attempt_10_cert.json",
            "3.7183312838",
            43,
            86104,
            1475,
            "open (0, 1/500)",
        ),
        (
            "attempt_9_cert.json",
            "3.7129317255",
            36,
            61521,
            1319,
            "open (0, 1/250)",
        ),
    ]
    results = {}
    for fn, exp_t10, exp_anc, exp_rows, exp_bps, exp_worst in targets:
        cert = strict_loads((DEEP_A / fn).read_text(encoding="utf-8"))
        res = verify_cert(cert)
        require(res["trunc_10"] == exp_t10, f"{fn} trunc_10 mismatch: {res['trunc_10']} != {exp_t10}")
        require(res["anchors"] == exp_anc, f"{fn} anchors mismatch: {res['anchors']} != {exp_anc}")
        require(res["constraints"] == exp_rows, f"{fn} rows mismatch: {res['constraints']} != {exp_rows}")
        require(res["breakpoints_incl_zero"] == exp_bps, f"{fn} bps mismatch: {res['breakpoints_incl_zero']} != {exp_bps}")
        require(res["first_worst"] == exp_worst, f"{fn} worst mismatch: {res['first_worst']} != {exp_worst}")
        results[fn] = res
        print(
            f"[OK] Tier 2 {fn}: trunc_10={res['trunc_10']} "
            f"({res['constraints']} rows, {res['anchors']} anchors, {res['breakpoints_incl_zero']} bps incl. 0, worst={res['first_worst']})"
        )

    dp10 = verify_dual_vs_primal_10(results["attempt_10_cert.json"])
    print(
        f"[OK] Dual-support vs primal-pool audit (#10): primal={dp10['primal_rows']} rows, "
        f"dual={dp10['dual_rows']} rows, dual Cell arities={dp10['dual_cell_arities']}, "
        f"primal-only={dp10['primal_only_families']}"
    )

    ceil_res = verify_ceiling_diagnostics()
    print(
        f"[OK] Continuum diagnostics (finite-pool witnesses, NOT #195 upper bounds): "
        f"c8={ceil_res['attempt_8_ceiling_trunc10']} (marginal AP4 excess={ceil_res['attempt_8_marginal_AP4_excess_trunc10']}), "
        f"c10={ceil_res['attempt_10_ceiling_trunc10']} (unadjusted CoreZ>1/2 min slack={ceil_res['attempt_10_coreZ_min_slack_gt_half_trunc10']}, "
        f"Overlap excess={ceil_res['attempt_10_overlap_excess_trunc10']}, "
        f"AP4/Fork6/Tri/TriLow={ceil_res['attempt_10_AP4_excess_trunc10']}/"
        f"{ceil_res['attempt_10_Fork6_excess_trunc10']}/"
        f"{ceil_res['attempt_10_Tri_excess_trunc10']}/"
        f"{ceil_res['attempt_10_TriLow_excess_trunc10']})"
    )

    leg_res = verify_legacy_baseline_rounding()
    print(
        f"[OK] Historical baseline rounding audit: {leg_res['exact_bound']} = "
        f"{leg_res['trunc_10']}... < 3.422028512 ({leg_res['breakpoints_incl_zero']} bps incl. 0)"
    )

    print("ALL_CHECKS_PASSED")


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Hardened exact rational verifier for Erdős #195 rank-growth certificates."
    )
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--cert", type=Path, help="Verify a specific JSON dual certificate file.")
    group.add_argument("--self-test", action="store_true", help="Run full Tier 1 + Tier 2 + ceiling + control suite.")
    args = parser.parse_args()

    if args.self_test:
        run_self_test()
    else:
        require(args.cert.is_file(), f"Certificate file not found: {args.cert}")
        cert = strict_loads(args.cert.read_text(encoding="utf-8"))
        res = verify_cert(cert)
        res.pop("_exact", None)
        print(json.dumps(res, indent=2))
        print("ALL_CHECKS_PASSED")


if __name__ == "__main__":
    try:
        main()
    except VerificationError as exc:
        sys.stderr.write(f"VERIFICATION_FAILED: {exc}\n")
        sys.exit(1)
