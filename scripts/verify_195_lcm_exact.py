#!/usr/bin/env python3
"""
Independent exact-arithmetic verifier for Erdős Problem #195 v1.2.0 dual certificate
(`attempt_14_cert.json`, targeting limsup_{r -> inf} T(r)/r >= 3.7537326836).

Design principles:
  - Pure Python 3 standard library only (zero third-party imports).
  - Exact arbitrary-precision integer + rational arithmetic: computes the exact LCM
    denominator L of all dual multipliers y_i, scales every y_i to an exact integer
    Y_i = num_i * (L // den_i), accumulates all dual combinations in exact `int`
    arithmetic, and performs the final breakpoint sweep in exact `fractions.Fraction`.
  - Strict family allowlist: ONLY the 12 reviewed paper-Theorem-6.1 inequality families
    (Rect, Cell, AP4, AP, Fork6, Tri, Glue, Fork, TriLow, F3a, Back, Bridge) are
    accepted; any Overlap / OverlapGen / Path / ZeroE-ChainT1 / unknown family is
    unconditionally rejected.
  - Zero bare `assert` statements (100% enforced under `python3 -O`).
  - Dedicated exit code 10 with `VIOLATION:` prefix on any mathematical or schema defect.
  - Direction-aware `--self-test` exercising 9 distinct planted defect classes plus a
    restored positive control (`CONTROL_OK`).
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction
import hashlib
from itertools import combinations, permutations, product
import json
import math
from pathlib import Path
import re
import subprocess
import sys


EXIT_VIOLATION = 10
ZERO = Fraction(0)
ONE = Fraction(1)
TARGET_LOWER_BOUND = Fraction(37537326836, 10000000000)

ALLOWED_FAMILIES = frozenset({
    "Rect",
    "Cell",
    "AP4",
    "AP",
    "Fork6",
    "Tri",
    "Glue",
    "Fork",
    "TriLow",
    "F3a",
    "Back",
    "Bridge",
})

EXACT_RATIONAL_RE = re.compile(r"^-?\d+(?:/\d+)?$")
EXACT_INT_RE = re.compile(r"^-?\d+$")


class CertViolation(ValueError):
    """Raised on any certificate, schema, or mathematical invariant violation."""


def check(condition: bool, message: str) -> None:
    if not condition:
        raise CertViolation(message)


def floor_decimal(q: Fraction, digits: int = 10) -> str:
    """Exact downward (floor) decimal expansion of a nonnegative Fraction."""
    check(q >= ZERO, f"floor_decimal requires q >= 0, got {q}")
    scale = 10 ** digits
    scaled = (q.numerator * scale) // q.denominator
    whole, frac = divmod(scaled, scale)
    return f"{whole}.{frac:0{digits}d}"


def load_strict_json(raw_text: str):
    """Parse JSON while forbidding duplicate keys, floating-point literals, and NaN/Inf."""

    def reject_duplicate_keys(pairs):
        mapping = {}
        for k, v in pairs:
            if k in mapping:
                raise CertViolation(f"duplicate JSON key: {k!r}")
            mapping[k] = v
        return mapping

    def reject_float(token: str):
        raise CertViolation(f"floating-point literal forbidden in exact certificate: {token!r}")

    def reject_nonfinite(token: str):
        raise CertViolation(f"non-finite JSON constant forbidden: {token!r}")

    try:
        return json.loads(
            raw_text,
            object_pairs_hook=reject_duplicate_keys,
            parse_float=reject_float,
            parse_constant=reject_nonfinite,
        )
    except json.JSONDecodeError as exc:
        raise CertViolation(f"malformed JSON: {exc}") from exc


_FRAC_CACHE: dict[str, Fraction] = {}
_INV_CACHE: dict[tuple[int, int], tuple[int, int]] = {}
_PAIR_KEY_CACHE: dict[tuple[tuple[int, int], tuple[int, int], tuple[int, int]], object] = {}
_TENSOR_TEMPLATE_CACHE: dict[tuple[tuple[int, int], ...], list[tuple[tuple[tuple[int, int], int], ...]]] = {}
_ZERO_PAIR = (0, 1)
_ONE_PAIR = (1, 1)


def _fp(q: Fraction) -> tuple[int, int]:
    """Exact canonical reduced (numerator, denominator) tuple for a Fraction (den > 0)."""
    return (q.numerator, q.denominator)


def parse_exact_fraction(value, field_name: str) -> Fraction:
    """Parse an exact rational from str, int (not bool), or Fraction."""
    tv = type(value)
    if tv is str:
        cached = _FRAC_CACHE.get(value)
        if cached is not None:
            return cached
        s = value.strip()
        check(
            bool(EXACT_RATIONAL_RE.match(s)),
            f"invalid exact rational string for {field_name}: {value!r}",
        )
        if "/" in s:
            num_s, den_s = s.split("/", 1)
            den = int(den_s)
            check(den != 0, f"zero denominator in {field_name}: {value!r}")
            res = Fraction(int(num_s), den)
        else:
            res = Fraction(int(s), 1)
        if len(_FRAC_CACHE) < 100000:
            _FRAC_CACHE[value] = res
        return res
    if tv is Fraction:
        return value
    if tv is int:
        return Fraction(value)
    raise CertViolation(f"expected exact rational for {field_name}, got {tv.__name__}")


def parse_exact_pos_fraction_pair(value, field_name: str) -> tuple[int, int]:
    """Parse a strictly positive exact rational and return positive (num, den) ints."""
    tv = type(value)
    if tv is str:
        s = value.strip()
        check(
            bool(EXACT_RATIONAL_RE.match(s)),
            f"invalid exact rational string for {field_name}: {value!r}",
        )
        if "/" in s:
            num_s, den_s = s.split("/", 1)
            num = int(num_s)
            den = int(den_s)
            check(den > 0 and num > 0, f"expected strictly positive rational for {field_name}, got {value!r}")
            return num, den
        num = int(s)
        check(num > 0, f"expected strictly positive rational for {field_name}, got {value!r}")
        return num, 1
    if tv is int:
        check(value > 0, f"expected strictly positive rational for {field_name}, got {value!r}")
        return value, 1
    if tv is Fraction:
        check(value > ZERO, f"expected strictly positive rational for {field_name}, got {value}")
        return value.numerator, value.denominator
    raise CertViolation(f"expected exact rational for {field_name}, got {tv.__name__}")


def parse_bitmask(val: Fraction, n_bins: int, label: str) -> int:
    check(val.denominator == 1, f"{label} mask must be an integer, got {val}")
    mask = int(val.numerator)
    check(0 <= mask < (1 << n_bins), f"{label} mask out of range [0, 2^{n_bins}): {mask}")
    return mask


# ---------------------------------------------------------------------------
# Canonical event-key algebra (scale & sign invariance of Theorem 6.1(1))
# ---------------------------------------------------------------------------

def _inv_pair(rp: tuple[int, int]) -> tuple[int, int]:
    inv = _INV_CACHE.get(rp)
    if inv is None:
        rn, rd = rp
        inv = (rd, rn) if rn > 0 else (-rd, -rn)
        _INV_CACHE[rp] = inv
    return inv


def canonical_pair_key(t1: Fraction, ratio: Fraction, t2: Fraction):
    """
    Canonical representative of P(X_1 > t1, X_ratio > t2) using scale/sign invariance
    (X_1, X_r) =_d (X_{1/r}, X_1).
    Keys use reduced (num, den) integer pairs (exact, zero Fraction hashing overhead).
    Returns:
      - None if event has probability 0 (t1 == 1 or t2 == 1)
      - ("gt", (tn, td)) for unary tail P(X_1 > t) (with (0, 1) representing constant 1)
      - ("P", p1, pr, p2) for genuine pair tail with 0 < t1, t2 < 1 and ratio != 0, 1.
    """
    p1 = (t1.numerator, t1.denominator)
    pr = (ratio.numerator, ratio.denominator)
    p2 = (t2.numerator, t2.denominator)
    ck = (p1, pr, p2)
    cached = _PAIR_KEY_CACHE.get(ck)
    if cached is not None:
        return None if cached is False else cached
    check(
        pr[0] != 0 and 0 <= p1[0] <= p1[1] and 0 <= p2[0] <= p2[1],
        f"invalid pair event parameters: t1={t1}, ratio={ratio}, t2={t2}",
    )
    if p1 == _ONE_PAIR or p2 == _ONE_PAIR:
        res = None
    elif p1 == _ZERO_PAIR:
        res = ("gt", p2)
    elif p2 == _ZERO_PAIR:
        res = ("gt", p1)
    elif pr == _ONE_PAIR:
        res = ("gt", p1 if p1[0] * p2[1] >= p2[0] * p1[1] else p2)
    else:
        inv_pr = _inv_pair(pr)
        lhs = p1[0] * p2[1]
        rhs = p2[0] * p1[1]
        if lhs < rhs:
            res = ("P", p1, pr, p2)
        elif lhs > rhs:
            res = ("P", p2, inv_pr, p1)
        else:
            # t1 == t2: compare ratio <= 1/ratio via exact cross-multiplication
            if pr[0] * inv_pr[1] <= inv_pr[0] * pr[1]:
                res = ("P", p1, pr, p2)
            else:
                res = ("P", p2, inv_pr, p1)
    if len(_PAIR_KEY_CACHE) < 500000:
        _PAIR_KEY_CACHE[ck] = False if res is None else res
    return res


def _tensor_templates(active_labels: tuple[Fraction, ...]):
    lbl_key = tuple((a.numerator, a.denominator) for a in active_labels)
    tmpl = _TENSOR_TEMPLATE_CACHE.get(lbl_key)
    if tmpl is not None:
        return tmpl
    m = len(active_labels)
    # For each normalizing label b in active_labels, pre-sort the scaled ratios (a_i / b, i).
    # Because labels in active_labels are distinct, all ratios a_i / b are distinct,
    # and any choice b whose minimum scaled ratio r_0 exceeds min_b r_0 can NEVER win
    # the lexicographic minimum of tuple((r_j, t_{idx_j})) for any cuts!
    all_tmpls = []
    min_r0 = None
    for b in active_labels:
        sorted_pairs = sorted(((active_labels[i] / b, i) for i in range(m)), key=lambda x: x[0])
        r0 = sorted_pairs[0][0]
        int_pairs = tuple(((r.numerator, r.denominator), i) for r, i in sorted_pairs)
        if min_r0 is None or r0 < min_r0:
            min_r0 = r0
            all_tmpls = [int_pairs]
        elif r0 == min_r0:
            all_tmpls.append(int_pairs)
    _TENSOR_TEMPLATE_CACHE[lbl_key] = all_tmpls
    return all_tmpls


def _tensor_cand_lt(a, b) -> bool:
    """Exact mathematical lexicographic comparison of two ((rn, rd), (cn, cd)) tensor tuples."""
    for (ra, ca), (rb, cb) in zip(a, b):
        if ra != rb:
            return ra[0] * rb[1] < rb[0] * ra[1]
        if ca != cb:
            return ca[0] * cb[1] < cb[0] * ca[1]
    return False


def canonical_tensor_key(labels: tuple[Fraction, ...], cuts: list[Fraction]):
    """Canonical representative of P(forall i, X_{labels[i]} > cuts[i])."""
    active_labels = []
    active_cuts = []
    for a, t in zip(labels, cuts):
        if t.numerator == t.denominator:
            return None
        if t.numerator != 0:
            active_labels.append(a)
            active_cuts.append((t.numerator, t.denominator))
    m = len(active_labels)
    if m == 0:
        return ("gt", _ZERO_PAIR)
    if m == 1:
        return ("gt", active_cuts[0])
    if m == 2:
        c0 = Fraction(active_cuts[0][0], active_cuts[0][1])
        c1 = Fraction(active_cuts[1][0], active_cuts[1][1])
        return canonical_pair_key(c0, active_labels[1] / active_labels[0], c1)
    tmpls = _tensor_templates(tuple(active_labels))
    if len(tmpls) == 1:
        ordered_pairs = tmpls[0]
        return ("T", tuple((rp, active_cuts[idx]) for rp, idx in ordered_pairs))
    best = None
    for ordered_pairs in tmpls:
        cand = tuple((rp, active_cuts[idx]) for rp, idx in ordered_pairs)
        if best is None or _tensor_cand_lt(cand, best):
            best = cand
    return ("T", best)


# ---------------------------------------------------------------------------
# First-principles Cell exclusion checker (independent of verify_195_bank.py)
# ---------------------------------------------------------------------------

_CELL_ORDER_CACHE: dict[tuple[Fraction, ...], list[tuple[tuple[int, ...], list[tuple[Fraction, int]]]]] = {}


def _valid_orders_for_labels(labels: tuple[Fraction, ...]):
    """
    Precompute all permutations of indices 0..k-1 that have no internal monotone 4-AP
    and no zero-predecessor 4-AP. For each surviving permutation, record every external
    predecessor check (|w|, pos_idx_of_x) that would force w < x if |w| <= |x| * lo_x.
    """
    cached = _CELL_ORDER_CACHE.get(labels)
    if cached is not None:
        return cached
    k = len(labels)
    label_to_idx = {a: idx for idx, a in enumerate(labels)}
    surviving = []
    for perm in permutations(range(k)):
        rank_of = {idx: pos for pos, idx in enumerate(perm)}
        external_guards: list[tuple[Fraction, int]] = []
        blocked = False
        for p1, p2, p3 in combinations(range(k), 3):
            i1, i2, i3 = perm[p1], perm[p2], perm[p3]
            a1, a2, a3 = labels[i1], labels[i2], labels[i3]
            if a1 + a3 != 2 * a2:
                continue
            w = 2 * a1 - a2
            if w == ZERO:
                # 0 precedes every nonzero label almost surely on Omega_0.
                blocked = True
                break
            w_idx = label_to_idx.get(w)
            if w_idx is not None:
                if rank_of[w_idx] < p1:
                    blocked = True
                    break
            else:
                external_guards.append((abs(w), i1))
        if not blocked:
            surviving.append((perm, external_guards))
    _CELL_ORDER_CACHE[labels] = surviving
    return surviving


def cell_box_is_impossible(labels: tuple[Fraction, ...], box: list[tuple[Fraction, Fraction]]) -> bool:
    """
    Return True iff NO total order on `labels` can satisfy all strict deadline
    implications |a_i| l_i < |a_j| h_j (for a_i before a_j) while avoiding every
    internal, zero-start, and external-predecessor monotone 4-AP.
    """
    abs_labels = [abs(a) for a in labels]
    min_deadlines = [abs_labels[i] * box[i][0] for i in range(len(labels))]
    max_deadlines = [abs_labels[i] * box[i][1] for i in range(len(labels))]

    for perm, ext_guards in _valid_orders_for_labels(labels):
        # Check whether any external predecessor w is forced before x (|w| <= |x| l_x).
        forced_ext = False
        for abs_w, x_idx in ext_guards:
            if abs_w <= min_deadlines[x_idx]:
                forced_ext = True
                break
        if forced_ext:
            continue
        # Check pairwise deadline feasibility: for every p < q in perm,
        # we need sup(|b_q| X_{b_q}) > inf(|b_p| X_{b_p}), i.e. max_deadlines[j] > min_deadlines[i].
        feasible = True
        k = len(perm)
        for p in range(k):
            low_p = min_deadlines[perm[p]]
            for q in range(p + 1, k):
                if max_deadlines[perm[q]] <= low_p:
                    feasible = False
                    break
            if not feasible:
                break
        if feasible:
            return False
    return True


# ---------------------------------------------------------------------------
# First-principles row accumulation across the 12 reviewed families
# ---------------------------------------------------------------------------

def _emit_rect(acc: dict, weight: int, ratio: Fraction, ix: tuple[Fraction, Fraction], iy: tuple[Fraction, Fraction]) -> None:
    """Add `weight * P(X_1 in (ix[0], ix[1]], X_ratio in (iy[0], iy[1]])` to `acc`."""
    x0, x1 = ix
    y0, y1 = iy
    for x, sx in ((x0, weight), (x1, -weight)):
        for y, sy in ((y0, 1), (y1, -1)):
            k = canonical_pair_key(x, ratio, y)
            if k is not None:
                acc[k] += sx * sy


def _emit_cond_tail(acc: dict, weight: int, lo: Fraction, hi: Fraction, ratio: Fraction, cut: Fraction) -> None:
    """Add `weight * P(X_1 in (lo, hi], X_ratio > cut)` to `acc`."""
    check(ZERO <= lo < hi <= ONE and ZERO <= cut <= ONE and ratio != ZERO,
          f"invalid conditioned tail: lo={lo}, hi={hi}, ratio={ratio}, cut={cut}")
    if cut == ONE:
        return
    k_lo = canonical_pair_key(lo, ratio, cut)
    if k_lo is not None:
        acc[k_lo] += weight
    k_hi = canonical_pair_key(hi, ratio, cut)
    if k_hi is not None:
        acc[k_hi] -= weight


def _emit_cond_interval(acc: dict, weight: int, lo: Fraction, hi: Fraction, ratio: Fraction, s: Fraction, t: Fraction) -> None:
    """Add `weight * P(X_1 in (lo, hi], X_ratio in (s, t])` to `acc`."""
    check(ZERO <= s < t <= ONE, f"invalid conditioned interval ({s}, {t}]")
    _emit_cond_tail(acc, weight, lo, hi, ratio, s)
    _emit_cond_tail(acc, -weight, lo, hi, ratio, t)


def accumulate_row(
    item: dict,
    Y: int,
    bins: list[tuple[Fraction, Fraction]],
    acc: dict,
) -> int:
    """
    Validate one constraint row of the 12 allowed families from first principles,
    accumulate its Y-scaled linear terms into `acc`, and return its Y-scaled RHS penalty.
    """
    kind = item["kind"]
    check(kind in ALLOWED_FAMILIES, f"disallowed constraint family (must be in 12 reviewed families): {kind!r}")

    if kind == "F3a":
        check(set(item.keys()) == {"kind", "t", "U3", "y"}, f"F3a unexpected keys: {sorted(item.keys())}")
        t = parse_exact_fraction(item["t"], "F3a.t")
        u3 = parse_exact_fraction(item["U3"], "F3a.U3")
        check(ONE < t < Fraction(2), f"F3a requires 1 < t < 2, got t={t}")
        a1 = t - ONE
        a2 = ONE / (ONE + t)
        a3 = (ONE + t) * u3 / (ONE + 2 * t)
        check(ZERO < a1 < ONE, f"F3a threshold t-1 out of (0,1): {a1}")
        check(ZERO < a2 < u3 <= ONE, f"F3a middle interval ({a2}, {u3}) invalid")
        check(ZERO < a3 < ONE, f"F3a third threshold out of (0,1): {a3}")
        acc[("gt", _fp(a1))] += Y
        acc[("gt", _fp(a2))] += Y
        if u3 < ONE:
            acc[("ge", _fp(u3))] -= Y
        acc[("gt", _fp(a3))] += Y
        return 2 * Y

    # All remaining 11 families carry exact keys {"kind", "args", "y"}
    check(set(item.keys()) == {"kind", "args", "y"}, f"{kind} unexpected keys: {sorted(item.keys())}")
    raw_args = item["args"]
    check(type(raw_args) is list, f"{kind}.args must be a JSON list")
    args = [parse_exact_fraction(v, f"{kind}.args") for v in raw_args]

    if kind == "Rect":
        check(len(args) == 5, f"Rect expects 5 args, got {len(args)}")
        r, l, h, p, q = args
        check(r != ZERO and ZERO <= l < h <= ONE and ZERO <= p < q <= ONE,
              f"invalid Rect params: {args}")
        # -P(X_1 in (l, h], X_r in (p, q]) <= 0
        _emit_rect(acc, -Y, r, (l, h), (p, q))
        return 0

    if kind == "Cell":
        check(len(args) >= 10 and (len(args) - 1) % 3 == 0, f"invalid Cell arg count: {len(args)}")
        sign_q = args[0]
        check(sign_q == ONE or sign_q == -ONE, f"Cell sign must be +1 or -1, got {sign_q}")
        sign = int(sign_q.numerator)
        labels = tuple(args[1::3])
        box = list(zip(args[2::3], args[3::3]))
        arity = len(labels)
        check(3 <= arity <= 5, f"Cell arity must be in [3, 5], got {arity}")
        check(len(set(labels)) == arity and all(a != ZERO for a in labels),
              f"Cell labels must be distinct and nonzero: {labels}")
        check(all(ZERO <= lo < hi <= ONE for lo, hi in box),
              f"Cell bin endpoints invalid: {box}")
        if sign == 1:
            check(
                cell_box_is_impossible(labels, box),
                f"Cell sign=+1 claimed on ALLOWED box: labels={labels}, box={box}",
            )
        # Inclusion-exclusion expansion of sign * P(forall i, X_{a_i} in (lo_i, hi_i]) <= 0.
        # Any corner with hi_i == 1 contributes probability 0 and is skipped immediately.
        corner_ranges = [(0,) if hi == ONE else (0, 1) for _, hi in box]
        signed_Y = Y if sign == 1 else -Y
        for corner in product(*corner_ranges):
            cuts = [box[i][corner[i]] for i in range(arity)]
            key = canonical_tensor_key(labels, cuts)
            if key is not None:
                acc[key] += -signed_Y if (sum(corner) & 1) else signed_Y
        return 0

    n_bins = len(bins)

    if kind == "AP4":
        check(len(args) == 7, f"AP4 expects 7 args, got {len(args)}")
        lo, h, x, d, tw, v, u = args
        check(ZERO <= lo < h <= ONE and x != ZERO and d != ZERO and ZERO < v <= ONE and ZERO < u <= ONE,
              f"invalid AP4 base params: {args}")
        w, y, z = x - d, x + d, x + 2 * d
        check(y != ZERO and z != ZERO, f"AP4 degenerate y={y} or z={z}")
        if w == ZERO:
            check(tw == ZERO, f"AP4 with w=0 requires tw=0, got {tw}")
            lo_x = ZERO
        else:
            check(ZERO < tw <= ONE, f"AP4 with w!=0 requires 0 < tw <= 1, got {tw}")
            lo_x = tw * abs(w / x)
        lo_y = v * abs(x / y)
        lo_z = u * abs(y / z)
        check(ZERO <= lo_x < v <= ONE, f"AP4 invalid lo_x={lo_x} vs v={v}")
        check(ZERO <= lo_y < u <= ONE, f"AP4 invalid lo_y={lo_y} vs u={u}")
        check(ZERO <= lo_z, f"AP4 invalid lo_z={lo_z}")
        if w != ZERO and tw < ONE:
            _emit_cond_tail(acc, -Y, lo, h, w, tw)
        _emit_cond_interval(acc, Y, lo, h, x, lo_x, v)
        _emit_cond_interval(acc, Y, lo, h, y, lo_y, u)
        if lo_z < ONE:
            _emit_cond_tail(acc, Y, lo, h, z, lo_z)
        _emit_cond_tail(acc, -2 * Y, lo, h, ONE, ZERO)
        return 0

    if kind == "Fork6":
        check(len(args) == 8, f"Fork6 expects 8 args, got {len(args)}")
        lo, h, a, d, ta, td, v, u = args
        check(ZERO <= lo < h <= ONE and a != ZERO and d != ZERO and a != d,
              f"invalid Fork6 pivots: {args}")
        check(ZERO < ta <= ONE and ZERO < td <= ONE and ZERO < v <= ONE and ZERO < u <= ONE,
              f"invalid Fork6 caps: {args}")
        p1, p2 = 2 * a - d, 3 * a - 2 * d
        q1, q2 = 2 * d - a, 3 * d - 2 * a
        check(p1 != ZERO and p2 != ZERO and q1 != ZERO and q2 != ZERO,
              f"Fork6 degenerate arm label: {(p1, p2, q1, q2)}")
        lo_p1, lo_p2 = ta * abs(a / p1), v * abs(p1 / p2)
        lo_q1, lo_q2 = td * abs(d / q1), u * abs(q1 / q2)
        check(ZERO <= lo_p1 < v <= ONE and ZERO <= lo_q1 < u <= ONE,
              f"Fork6 invalid threshold ordering: {(lo_p1, v, lo_q1, u)}")
        if ta < ONE:
            _emit_cond_tail(acc, -Y, lo, h, a, ta)
        _emit_cond_interval(acc, Y, lo, h, p1, lo_p1, v)
        if lo_p2 < ONE:
            _emit_cond_tail(acc, Y, lo, h, p2, lo_p2)
        if td < ONE:
            _emit_cond_tail(acc, -Y, lo, h, d, td)
        _emit_cond_interval(acc, Y, lo, h, q1, lo_q1, u)
        if lo_q2 < ONE:
            _emit_cond_tail(acc, Y, lo, h, q2, lo_q2)
        _emit_cond_tail(acc, -3 * Y, lo, h, ONE, ZERO)
        return 0

    if kind == "Tri":
        check(len(args) == 5, f"Tri expects 5 args, got {len(args)}")
        a, b, p, q, mask_q = args
        check(a != ZERO and b != ZERO and ZERO < p < ONE and ZERO < q < ONE,
              f"invalid Tri params: {args}")
        mask = parse_bitmask(mask_q, n_bins, "Tri")
        k_top = canonical_pair_key(p, b / a, q)
        if k_top is not None:
            acc[k_top] += Y
        for idx, (bl, bh) in enumerate(bins):
            if (mask >> idx) & 1:
                _emit_cond_tail(acc, -Y, bl, bh, a, p)
            else:
                _emit_cond_tail(acc, -Y, bl, bh, b, q)
        return 0

    if kind == "TriLow":
        check(len(args) == 5, f"TriLow expects 5 args, got {len(args)}")
        a, b, p, q, mask_q = args
        check(a != ZERO and b != ZERO and ZERO < p < ONE and ZERO < q < ONE,
              f"invalid TriLow params: {args}")
        mask = parse_bitmask(mask_q, n_bins, "TriLow")
        k_top = canonical_pair_key(p, b / a, q)
        if k_top is not None:
            acc[k_top] -= Y
        for idx, (bl, bh) in enumerate(bins):
            if (mask >> idx) & 1:
                _emit_cond_tail(acc, Y, bl, bh, a, p)
                _emit_cond_tail(acc, Y, bl, bh, b, q)
                acc[("gt", _fp(bl))] -= Y
                if bh < ONE:
                    acc[("gt", _fp(bh))] += Y
        return 0

    if kind == "Glue":
        check(len(args) == 6, f"Glue expects 6 args, got {len(args)}")
        a, b, p, q, sign_q, mask_q = args
        check(a != ZERO and b != ZERO and ZERO < p < ONE and ZERO < q < ONE and sign_q in (-ONE, ONE),
              f"invalid Glue params: {args}")
        mask = parse_bitmask(mask_q, n_bins, "Glue")
        P = (p, ONE)
        Q = (q, ONE) if sign_q == ONE else (ZERO, q)
        _emit_rect(acc, Y, b / a, P, Q)
        for idx, b_int in enumerate(bins):
            if (mask >> idx) & 1:
                _emit_rect(acc, -Y, a, b_int, P)
            else:
                _emit_rect(acc, -Y, b, b_int, Q)
        return 0

    if kind == "Bridge":
        check(len(args) == 3, f"Bridge expects 3 args, got {len(args)}")
        d, m_q, n_q = args
        check(d > ZERO, f"Bridge requires d > 0, got {d}")
        m_mask = parse_bitmask(m_q, n_bins, "Bridge.m")
        n_mask = parse_bitmask(n_q, n_bins, "Bridge.n")
        w, y, z = ONE - d, ONE + d, ONE + 2 * d
        chosen_m = [b_int for idx, b_int in enumerate(bins) if (m_mask >> idx) & 1]
        chosen_n = [b_int for idx, b_int in enumerate(bins) if (n_mask >> idx) & 1]
        for bm in chosen_m:
            if w != ZERO and bm[0] < abs(w):
                _emit_rect(acc, -Y, w, bm, (bm[0] / abs(w), ONE))
            for bn in chosen_n:
                if bm[1] <= y * bn[0]:
                    _emit_rect(acc, Y, y, bm, bn)
        for bn in chosen_n:
            _emit_rect(acc, -Y, z / y, bn, (ZERO, bn[1] * y / z))
        return 0

    # Remaining 3 families (AP, Fork, Back) share 6 arguments (l, h, x, d, v, u).
    check(len(args) == 6, f"{kind} expects 6 args, got {len(args)}")
    l, h, x, d, v, u = args
    check(ZERO <= l < h <= ONE and x != ZERO and d != ZERO and ZERO < v <= ONE and ZERO < u <= ONE,
          f"invalid {kind} params: {args}")

    def cap(r: Fraction) -> Fraction:
        return h if r == ONE else ONE

    if kind == "Fork":
        check(x * d < ZERO, f"Fork requires opposite-sign pivots x*d < 0, got x={x}, d={d}")
        for a_, b_, t_ in ((x, d, v), (d, x, u)):
            y_lbl, z_lbl = 2 * a_ - b_, 3 * a_ - 2 * b_
            check(y_lbl != ZERO and z_lbl != ZERO, f"Fork degenerate label")
            _emit_cond_interval(acc, Y, l, h, y_lbl, cap(a_) * abs(a_ / y_lbl), t_)
            cut_z = t_ * abs(y_lbl / z_lbl)
            if cut_z < ONE:
                _emit_cond_tail(acc, Y, l, h, z_lbl, cut_z)
        _emit_cond_tail(acc, -3 * Y, l, h, ONE, ZERO)
        return 0

    if kind == "AP":
        check(x * d > ZERO, f"AP requires same-sign x*d > 0, got x={x}, d={d}")
        w, y, z = x - d, x + d, x + 2 * d
        check(y != ZERO and z != ZERO, f"AP degenerate label")
        _emit_cond_interval(acc, Y, l, h, x, cap(w) * abs(w / x), v)
        _emit_cond_interval(acc, Y, l, h, y, v * abs(x / y), u)
        cut_z = u * abs(y / z)
        if cut_z < ONE:
            _emit_cond_tail(acc, Y, l, h, z, cut_z)
        _emit_cond_tail(acc, -2 * Y, l, h, ONE, ZERO)
        return 0

    if kind == "Back":
        w, y, z = x - d, x + d, x + 2 * d
        check(
            x * d > ZERO and w != ZERO and x == ONE and v == h and l > ZERO and y != ZERO and z != ZERO,
            f"invalid Back params: {args}",
        )
        cut_w = l / abs(w)
        if cut_w < ONE:
            _emit_cond_tail(acc, -Y, l, h, w, cut_w)
        _emit_cond_interval(acc, Y, l, h, y, v * abs(x / y), u)
        cut_z = u * abs(y / z)
        if cut_z < ONE:
            _emit_cond_tail(acc, Y, l, h, z, cut_z)
        _emit_cond_tail(acc, -Y, l, h, ONE, ZERO)
        return 0

    raise CertViolation(f"unhandled family: {kind!r}")


# ---------------------------------------------------------------------------
# Core certificate verifier (exact LCM integer accumulation + exact Fraction sweep)
# ---------------------------------------------------------------------------

def verify_certificate_dict(cert: dict, min_bound: Fraction | None = None) -> dict:
    """Verify a parsed certificate object in exact integer/rational arithmetic."""
    check(type(cert) is dict, f"certificate root must be a JSON object, got {type(cert).__name__}")
    check(
        set(cert.keys()) == {"bound", "anchors", "constraints"},
        f"unexpected top-level keys: {sorted(cert.keys())}",
    )
    claimed_bound = parse_exact_fraction(cert["bound"], "bound")
    check(claimed_bound > ZERO, f"claimed bound must be positive, got {claimed_bound}")

    raw_anchors = cert["anchors"]
    check(type(raw_anchors) is list, "'anchors' must be a JSON list")
    anchors = [parse_exact_fraction(v, "anchor") for v in raw_anchors]
    for idx, a in enumerate(anchors):
        check(ZERO < a < ONE, f"anchor[{idx}] out of (0, 1): {a}")
        if idx > 0:
            check(anchors[idx - 1] < a, f"anchors not strictly increasing at index {idx}: {anchors[idx-1]} >= {a}")
    bins = list(zip([ZERO] + anchors, anchors + [ONE]))

    raw_constraints = cert["constraints"]
    check(type(raw_constraints) is list and len(raw_constraints) > 0, "'constraints' must be a non-empty list")

    # Pass 1: strictly parse every dual multiplier y_i > 0 and compute exact LCM denominator L.
    parsed_y: list[tuple[int, int]] = []
    family_counts: dict[str, int] = defaultdict(int)
    cell_arities: dict[int, int] = defaultdict(int)
    unique_dens: set[int] = set()

    for idx, row in enumerate(raw_constraints):
        check(type(row) is dict, f"constraint[{idx}] must be an object")
        check("kind" in row and type(row["kind"]) is str, f"constraint[{idx}] missing string 'kind'")
        check("y" in row, f"constraint[{idx}] missing dual weight 'y'")
        kind = row["kind"]
        check(kind in ALLOWED_FAMILIES, f"constraint[{idx}] uses disallowed family {kind!r}")
        num, den = parse_exact_pos_fraction_pair(row["y"], f"constraint[{idx}].y")
        parsed_y.append((num, den))
        unique_dens.add(den)
        family_counts[kind] += 1
        if kind == "Cell":
            raw_a = row.get("args")
            check(type(raw_a) is list and len(raw_a) >= 10 and (len(raw_a) - 1) % 3 == 0,
                  f"constraint[{idx}] invalid Cell args length")
            cell_arities[(len(raw_a) - 1) // 3] += 1

    L = 1
    for den in unique_dens:
        L = math.lcm(L, den)
    check(L > 0, "LCM denominator must be positive")
    scale_by_den = {}
    for den in unique_dens:
        q_scale, rem = divmod(L, den)
        check(rem == 0, f"internal LCM divisibility failure for den={den}")
        scale_by_den[den] = q_scale

    # Pass 2: exact integer accumulation across all constraints.
    acc: dict = defaultdict(int)
    total_penalty_num = 0
    for row, (num, den) in zip(raw_constraints, parsed_y):
        Y = num * scale_by_den[den]
        check(Y > 0, f"scaled integer weight must be positive, got {Y}")
        total_penalty_num += accumulate_row(row, Y, bins, acc)

    # Pass 3: verify EVERY pair and tensor variable cancels to exact integer 0,
    # and collect all marginal breakpoints across (0, 1].
    gt_coeffs: dict[Fraction, int] = defaultdict(int)
    ge_coeffs: dict[Fraction, int] = defaultdict(int)
    breakpoints: set[Fraction] = {ZERO, ONE}
    pair_vars_checked = 0
    tensor_vars_checked = 0

    for key, coeff in acc.items():
        tag = key[0]
        if tag == "gt":
            tn, td = key[1]
            if coeff != 0:
                t = Fraction(tn, td)
                gt_coeffs[t] += coeff
                breakpoints.add(t)
        elif tag == "ge":
            tn, td = key[1]
            if coeff != 0:
                t = Fraction(tn, td)
                ge_coeffs[t] += coeff
                breakpoints.add(t)
        elif tag == "P":
            pair_vars_checked += 1
            check(coeff == 0, f"uncancelled pair variable {key} has integer residual {coeff}")
        elif tag == "T":
            tensor_vars_checked += 1
            check(coeff == 0, f"uncancelled tensor variable {key} has integer residual {coeff}")
        else:
            raise CertViolation(f"unexpected accumulator key tag: {key!r}")

    # Pass 4: exact breakpoint sweep across all of (0, 1] using exact Fraction arithmetic.
    sorted_bps = sorted(breakpoints)
    check(sorted_bps[0] == ZERO and sorted_bps[-1] == ONE, "breakpoints must cover [0, 1]")

    # At x in (0, p_1), strict tail X > 0 holds with value 1; subtract total penalty.
    running_num = gt_coeffs[ZERO] - total_penalty_num
    best_val: Fraction | None = None
    best_region = ""
    prev = ZERO

    for p in sorted_bps[1:]:
        check(prev < p <= ONE, f"invalid breakpoint order: {prev} vs {p}")
        # On open interval (prev, p), 2/x decreases strictly to its infimum 2/p at the right endpoint.
        val_open = Fraction(2, 1) / p + Fraction(running_num, L)
        if best_val is None or val_open < best_val:
            best_val = val_open
            best_region = f"open ({prev}, {p})"

        # At exact point p, closed tails X >= p activate (strict tails X > p do not yet).
        running_num += ge_coeffs[p]
        val_pt = Fraction(2, 1) / p + Fraction(running_num, L)
        if val_pt < best_val:
            best_val = val_pt
            best_region = f"point {p}"

        # Immediately to the right of p, strict tails X > p activate.
        running_num += gt_coeffs[p]
        prev = p

    check(best_val is not None, "breakpoint sweep produced no intervals")
    check(
        best_val == claimed_bound,
        f"verified exact bound {best_val} != claimed bound {claimed_bound}",
    )
    if min_bound is not None:
        check(
            best_val >= min_bound,
            f"verified exact bound {best_val} < required lower threshold {min_bound}",
        )

    return {
        "exact_bound": f"{best_val.numerator}/{best_val.denominator}",
        "bound_float": float(best_val),
        "trunc_10": floor_decimal(best_val, 10),
        "trunc_12": floor_decimal(best_val, 12),
        "margin_above_3_7537326836": f"{float(best_val - TARGET_LOWER_BOUND):.3e}",
        "anchors": len(anchors),
        "constraints": len(raw_constraints),
        "breakpoints_incl_zero": len(sorted_bps),
        "positive_breakpoints": len(sorted_bps) - 1,
        "lcm_digits": len(str(L)),
        "pair_vars_cancelled": pair_vars_checked,
        "tensor_vars_cancelled": tensor_vars_checked,
        "overlap_rows": 0,
        "first_worst": best_region,
        "counts": dict(sorted(family_counts.items())),
        "cell_arities": dict(sorted(cell_arities.items())),
    }


def verify_certificate_file(cert_path: Path, min_bound: Fraction | None = None) -> dict:
    check(cert_path.is_file(), f"certificate file not found: {cert_path}")
    raw_bytes = cert_path.read_bytes()
    sha256 = hashlib.sha256(raw_bytes).hexdigest()
    cert = load_strict_json(raw_bytes.decode("utf-8"))
    result = verify_certificate_dict(cert, min_bound=min_bound)
    result["cert_file"] = cert_path.name
    result["cert_sha256"] = sha256
    return result


# ---------------------------------------------------------------------------
# Planted failure cases & direction-aware --self-test
# ---------------------------------------------------------------------------

def _baseline_valid_cert() -> dict:
    """Minimal exact valid certificate proving limsup T(r)/r >= 3 (F3a + balanced Rect pair)."""
    # Simple exact valid certificate:
    #   F1(1) equivalent? Use F3a(t=3/2, U3=1):
    #     t-1 = 1/2, 1/(1+t) = 2/5, (1+t)/(1+2t) = 5/8, RHS = 2.
    #     With y = 1: sum = 1_{x>1/2} + 1_{x>2/5} + 1_{x>5/8} - 2.
    #     On (0, 2/5]: min at 2/5 is 2/(2/5) - 2 = 3.
    #     On (2/5, 1/2]: min at 1/2 is 4 + 1 - 2 = 3.
    #     On (1/2, 5/8]: min at 5/8 is 16/5 + 2 - 2 = 16/5 = 3.2.
    #     On (5/8, 1]: min at 1 is 2 + 3 - 2 = 3.
    #   Exact bound = 3!
    # Also include a balanced pair of Rect + Cell? Even simpler: F3a(3/2, 1) with y=1 gives exact bound 3/1,
    # and we add a valid sign=+1 impossible 3-Cell plus matching canceling sign=-1 3-Cell? No, sign=+1 + sign=-1
    # on the same impossible box cancels to 0 while exercising Cell impossibility check and tensor cancellation!
    return {
        "bound": "3/1",
        "anchors": ["1/3", "2/3"],
        "constraints": [
            {"kind": "F3a", "t": "3/2", "U3": "1", "y": "1"},
            # Impossible 3-Cell (0, 1, 2, 3) with X_1 > 0, X_2 > 1/2, X_3 > 2/3 -> 1 < 2 < 3 and 0 < 1
            {"kind": "Cell", "args": ["1", "1", "0", "1", "2", "1/2", "1", "3", "2/3", "1"], "y": "1/5"},
            {"kind": "Cell", "args": ["-1", "1", "0", "1", "2", "1/2", "1", "3", "2/3", "1"], "y": "1/5"},
        ],
    }


PLANTED_DEFECT_NAMES = (
    "forbidden_overlap_family",
    "forbidden_unreviewed_family",
    "duplicate_json_key",
    "float_literal",
    "nonpositive_weight",
    "inflated_bound",
    "uncancelled_tensor",
    "allowed_cell_positive_sign",
    "bad_parameter_guard",
)


def run_planted_case(defect_name: str) -> None:
    """Execute one planted defect against the real verification functions (must raise CertViolation)."""
    base = _baseline_valid_cert()

    if defect_name == "forbidden_overlap_family":
        bad = dict(base, constraints=list(base["constraints"]) + [
            {"kind": "Overlap", "args": ["107/50", "2199/1000", "11/16", "11/17", "28"], "y": "1"}
        ])
        verify_certificate_dict(bad)
        return

    if defect_name == "forbidden_unreviewed_family":
        bad = dict(base, constraints=list(base["constraints"]) + [
            {"kind": "Path", "l": "3/2", "u": "8/5", "x": ["1", "3/2"], "y": "1"}
        ])
        verify_certificate_dict(bad)
        return

    if defect_name == "duplicate_json_key":
        load_strict_json('{"bound":"3/1","bound":"3/1","anchors":[],"constraints":[]}')
        return

    if defect_name == "float_literal":
        load_strict_json('{"bound":3.0,"anchors":[],"constraints":[]}')
        return

    if defect_name == "nonpositive_weight":
        bad = dict(base, constraints=[{"kind": "F3a", "t": "3/2", "U3": "1", "y": "0"}])
        verify_certificate_dict(bad)
        return

    if defect_name == "inflated_bound":
        # Direction-aware check: claiming 3 + 10^-18 > 3 must fail!
        bad = dict(base, bound="3000000000000000001/1000000000000000000")
        verify_certificate_dict(bad)
        return

    if defect_name == "uncancelled_tensor":
        # Drop the cancelling sign=-1 Cell so a 3-way tensor residual remains nonzero.
        bad = dict(base, constraints=base["constraints"][:2])
        verify_certificate_dict(bad)
        return

    if defect_name == "allowed_cell_positive_sign":
        # Relax the third coordinate to (0, 1] so the box admits a valid 4-AP-free ordering (3 < 2 < 1).
        bad = dict(base, constraints=[
            {"kind": "F3a", "t": "3/2", "U3": "1", "y": "1"},
            {"kind": "Cell", "args": ["1", "1", "0", "1", "2", "1/2", "1", "3", "0", "1"], "y": "1/5"},
            {"kind": "Cell", "args": ["-1", "1", "0", "1", "2", "1/2", "1", "3", "0", "1"], "y": "1/5"},
        ])
        verify_certificate_dict(bad)
        return

    if defect_name == "bad_parameter_guard":
        # AP4 with w = x - d = 0 requires tw == 0; planting tw = 1/2 must fail.
        bad = dict(base, constraints=list(base["constraints"]) + [
            {"kind": "AP4", "args": ["0", "1/3", "1/2", "1/2", "1/2", "1", "1"], "y": "1"}
        ])
        verify_certificate_dict(bad)
        return

    raise CertViolation(f"unknown planted defect name: {defect_name!r}")


def run_self_test() -> int:
    """
    Run all 9 planted failure controls via fresh subprocesses (checking exact exit code 10
    and structured `VIOLATION:` output) AND run the positive control on the restored baseline.
    """
    script_path = Path(__file__).resolve()
    for defect in PLANTED_DEFECT_NAMES:
        proc = subprocess.run(
            [sys.executable, "-O", str(script_path), "--plant", defect],
            capture_output=True,
            text=True,
            check=False,
        )
        combined = (proc.stdout or "") + (proc.stderr or "")
        if proc.returncode != EXIT_VIOLATION or "VIOLATION:" not in combined:
            print(
                f"VIOLATION: self-test defect {defect!r} did not exit {EXIT_VIOLATION} with VIOLATION: "
                f"(got rc={proc.returncode}, out={combined.strip()!r})",
                file=sys.stderr,
            )
            return EXIT_VIOLATION
        print(f"[SELF-TEST NEGATIVE OK] {defect} -> exit {proc.returncode} ({combined.strip().splitlines()[-1]})")

    # Positive control on restored baseline valid certificate
    res = verify_certificate_dict(_baseline_valid_cert(), min_bound=Fraction(3, 1))
    check(res["exact_bound"] == "3/1" and res["overlap_rows"] == 0, "positive control mismatch")
    print(f"[SELF-TEST POSITIVE OK] restored valid baseline -> exact={res['exact_bound']} (float={res['bound_float']:.10f})")
    print("CONTROL_OK")
    return 0


def emit_constants_manifest(out_path: Path, result: dict) -> None:
    script_path = Path(__file__).resolve()
    script_sha = hashlib.sha256(script_path.read_bytes()).hexdigest()
    manifest = {
        "script": script_path.name,
        "script_sha256": script_sha,
        "constants": {
            "V120_TRUNC_10": result["trunc_10"],
            "V120_TRUNC_12": result["trunc_12"],
            "V120_EXACT_BOUND": result["exact_bound"],
            "V120_ANCHORS": str(result["anchors"]),
            "V120_CONSTRAINTS": str(result["constraints"]),
            "V120_BREAKPOINTS": str(result["breakpoints_incl_zero"]),
            "V120_FIRST_WORST": result["first_worst"],
            "V120_OVERLAP_ROWS": str(result["overlap_rows"]),
            "V120_CERT_SHA256": result["cert_sha256"],
            "V120_RECT_ROWS": str(result["counts"]["Rect"]),
            "V120_CELL_ROWS": str(result["counts"]["Cell"]),
            "V120_AP4_ROWS": str(result["counts"]["AP4"]),
            "V120_FORK6_ROWS": str(result["counts"]["Fork6"]),
        },
    }
    out_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Independent exact-arithmetic verifier for Erdős #195 v1.2.0 (attempt_14_cert.json)."
    )
    parser.add_argument(
        "--cert",
        type=Path,
        default=Path(__file__).resolve().parents[1] / "data" / "attempt_14_cert.json",
        help="Path to exact rational certificate JSON (default: data/attempt_14_cert.json).",
    )
    parser.add_argument(
        "--emit-constants",
        type=Path,
        default=None,
        help="Optional path to write single-source-of-truth constants.json.",
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run 9 planted negative controls (exit 10 + VIOLATION:) and positive control (CONTROL_OK).",
    )
    parser.add_argument(
        "--plant",
        choices=PLANTED_DEFECT_NAMES,
        default=None,
        help="Trigger one planted defect directly against the real verifier (exits 10 + VIOLATION:).",
    )
    args = parser.parse_args(argv)

    try:
        if args.plant is not None:
            run_planted_case(args.plant)
            print(f"VIOLATION: planted case {args.plant!r} unexpectedly passed", file=sys.stderr)
            return EXIT_VIOLATION

        if args.self_test:
            return run_self_test()

        result = verify_certificate_file(args.cert, min_bound=TARGET_LOWER_BOUND)
        if args.emit_constants is not None:
            emit_constants_manifest(args.emit_constants, result)

        print(f"cert_file: {result['cert_file']}")
        print(f"cert_sha256: {result['cert_sha256']}")
        print(f"constraints: {result['constraints']} (anchors: {result['anchors']}, breakpoints_incl_zero: {result['breakpoints_incl_zero']})")
        print(f"lcm_denominator_digits: {result['lcm_digits']}")
        print(f"cancelled_vars: pairs={result['pair_vars_cancelled']}, tensors={result['tensor_vars_cancelled']}")
        print(f"overlap_rows: {result['overlap_rows']}")
        print(f"families: {json.dumps(result['counts'], sort_keys=True)}")
        print(f"cell_arities: {json.dumps(result['cell_arities'], sort_keys=True)}")
        print(f"first_worst: {result['first_worst']}")
        print(f"exact_bound: {result['exact_bound']}")
        print(f"bound_float: {result['bound_float']:.12f} (margin_above_3.7537326836: +{result['margin_above_3_7537326836']})")
        print(f"trunc_10: {result['trunc_10']}")
        print(f"trunc_12: {result['trunc_12']}")
        print("ALL_CHECKS_PASSED")
        return 0
    except CertViolation as exc:
        print(f"VIOLATION: {exc}", file=sys.stderr)
        return EXIT_VIOLATION


if __name__ == "__main__":
    raise SystemExit(main())
