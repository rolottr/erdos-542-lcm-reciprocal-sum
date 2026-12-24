#!/usr/bin/env python3
"""Gate 0 verifier for the Erdos #542 window-packing packet (min A = 5 and min A = 6).

Exact integer / rational arithmetic only (python3 >= 3.9 standard library).  This script mirrors,
step for step, the pure-kernel Lean certificate in `lean/Erdos542/WindowPacking.lean`:

  C1  coverage       c_j = sum_{k<=j} alpha_{floor(j/k)} / k >= 1  for j = 1..5
                     (alpha = (1, 1/2, 1/6, 1/6, 0)); Lean `winAlpha_covers`.
  C2  finite range   rounded integer certificate `winCheck` (D = 10^6) is < D for every
                     201 <= n <= 1000 and q in {2,..,6}; Lean `win_ok_*` decide blocks.
  C3  tail           the analytic bound  1/q + (1-1/q)(S4 + E1(n)) + E2(n)  is < 1 at n = 1001 for
                     q = 2..6 with S4 := 5.8865/6 (Lean `winWeight_tail_core`), including the two
                     rounded constants  E1 < 33/10000  and  E2 < 1/199  (Lean `winWeight_tail`),
                     under a rigorous rational bound  ln(360) < 5.8865 (Lean `log_360_lt`).
  C4  optimality     alpha is the exact optimum of the window layer LP for Q = 5 (LP duality with an
                     explicit rounded-down rational dual vector q >= 0, A^T q <= lo, checked in exact
                     arithmetic against rigorous lower bounds lo_i on the layer logarithms).
  C5  barrier        the optimal layer LP for Q = 6 exceeds 1, so no layer-constant window weight
                     can eliminate q = 7 (same exact dual certificate, rigorous log bounds).
  C6  sanity         brute force over ALL subsets of [1,n], n <= 13: the packing inequality
                     sum_{a in A} 1/a <= B(q,n) holds for every LCM-free A containing q <= 6.
  C7  differential   float-vs-exact and rounding-loss cross-checks at the extremal points.
  C8  design check    compact modular window certificate for q = 7 (72 rational parameters, weights
                     c_{floor(n/m),gcd(m,420)} / m): exact coverage of all 72 admissible types (hence
                     coverage for EVERY n) and exact mass < 1 on a finite range.  Not in the Lean build:
                     the tail beyond the finite range is not proved.

A positive run is finite evidence plus an exact check of the certificate arithmetic; the proof is
the Lean kernel check (lean_gate.py), not this script.  `--self-test` plants direction-aware
mutations into the real `run_all_checks` (exit 10 + `VIOLATION:` per plant + `CONTROL_OK` on the
restored control); `--self-test-control` runs the unmutated control (exit 0 + `CONTROL_OK`).
The constants manifest written by the main run carries the reserved keys `script` and
`script_sha256`, binding it to the bytes of this file (`tools/packet_gate.py check`).

Scope of C2: the Gate-0 sweep covers q in {2, ..., 6}; the pure-kernel `decide` blocks of
`Erdos542/WindowPacking.lean` cover q in {5, 6} only (q in {2, 3, 4} is routed through
`Erdos542/SmallMin.lean`).  The per-q maxima are reported next to the overall maximum.
"""
import argparse
import hashlib
import json
import math
import os
import sys
from fractions import Fraction as Fr

D = 1000000                 # integer-rounding denominator of the Lean certificate `winCheck`
ALPHA = {1: Fr(1), 2: Fr(1, 2), 3: Fr(1, 6), 4: Fr(1, 6), 5: Fr(0)}   # winAlpha 1..5
N_FIN_LO, N_FIN_HI = 201, 1000    # decide range in Lean
N_TAIL = 1001                      # tail threshold in Lean
S4_HI = Fr(58865, 60000)           # Lean upper constant for ln(360)/6
LN360_HI = Fr(58865, 10000)        # Lean: ln 360 < 5.8865
E1_CAP = Fr(33, 10000)             # Lean: E1 < 33/10000
E2_CAP = Fr(1, 199)                # Lean: E2 < 1/199
E1_CONST = Fr(1, 1000) + Fr(1, 2) * Fr(2, 999) + Fr(1, 6) * Fr(3, 998) + Fr(1, 6) * Fr(4, 997)
E2_CONST = Fr(1, 500) + Fr(1, 2) * Fr(1, 333) + Fr(1, 6) * Fr(1, 250) + Fr(1, 6) * Fr(1, 200)


def fmt(x, digits=12):
    return "%.*f" % (digits, float(x))


# ----------------------------------------------------------------------------------------------
# rigorous logarithm bounds (ln x = 2 atanh((x-1)/(x+1)), binary argument reduction)
# ----------------------------------------------------------------------------------------------
def ln_atanh_bounds(num, den, terms=48):
    """Rigorous (lo, hi) rational bounds on ln(num/den) for 1 <= num/den <= 2."""
    if not (den <= num <= 2 * den):
        raise SystemExit("ln_atanh_bounds: need 1 <= num/den <= 2 (got %s/%s)" % (num, den))
    y = Fr(num - den, num + den)
    y2 = y * y
    s, y2k = Fr(0), Fr(1)
    for k in range(terms):
        s += y2k / (2 * k + 1)
        y2k *= y2
    s *= 2 * y
    tail = 2 * y ** (2 * terms + 1) / (2 * terms + 1) / (1 - y2)
    return s, s + tail


LN2 = ln_atanh_bounds(2, 1)


def ln_bounds(x, terms=48):
    """Rigorous (lo, hi) rational bounds on ln(x), integer x >= 1 (x = 2^e * x1, x1 in [1, 2))."""
    if x < 1:
        raise SystemExit("ln_bounds: need x >= 1")
    e = x.bit_length() - 1
    lo1, hi1 = ln_atanh_bounds(x, 1 << e, terms)
    return e * LN2[0] + lo1, e * LN2[1] + hi1


def ln_ratio_bounds(a, b, terms=48):
    """Rigorous (lo, hi) bounds on ln(a/b) for integers 1 <= b <= a."""
    lo, hi = ln_bounds(a, terms)
    if b == 1:
        return lo, hi
    lob, hib = ln_bounds(b, terms)
    return lo - hib, hi - lob


# ----------------------------------------------------------------------------------------------
# real verification functions (also used, mutated, by the self-test)
# ----------------------------------------------------------------------------------------------
def coverage(alpha, j):
    """c_j = sum_{k<=j} alpha_{floor(j/k)} / k  (exact)."""
    return sum((alpha.get(j // k, Fr(0)) / k for k in range(1, j + 1)), Fr(0))


def win_check(q, n, d=D):
    """Exact mirror of Lean `winCheck q n` (integer total; certificate holds iff total < d).

    The Lean certificate evaluates each layer with the binary-split sum `natSumBin` (base chunks of
    at most 64 values, so kernel reduction stays within the default recursion depth); `natSumBin_eq`
    proves it equals the plain sum, which is what is mirrored here value for value."""
    total = d // q + 1
    for m in range(n // 2 + 1, n + 1):
        if m % q:
            total += d // (1 * m) + 1          # Lean: `1000000 / (1 * m) + 1` (layer coefficient c = 1)
    for m in range(n // 3 + 1, n // 2 + 1):
        if m % q:
            total += d // (2 * m) + 1
    for m in range(n // 4 + 1, n // 3 + 1):
        if m % q:
            total += d // (6 * m) + 1
    for m in range(n // 5 + 1, n // 4 + 1):
        if m % q:
            total += d // (6 * m) + 1
    return total


def window_bound(q, n, alpha=ALPHA):
    """Exact B(q,n) = 1/q + sum_{n/6 < m <= n, q !| m} alpha_{floor(n/m)} / m  (Fractions)."""
    total = Fr(1, q)
    for m in range(n // 6 + 1, n + 1):
        if m % q:
            total += alpha.get(n // m, Fr(0)) / m
    return total


def window_bound_scaled(q, n, alpha_den, scale):
    """scale * B(q,n) as an exact integer: the same sum as window_bound, evaluated over one common
    denominator.  alpha_den maps a layer index i to the denominator d_i of alpha_i = 1 / d_i (absent
    == zero coefficient); the sum is exact whenever d * m divides scale for every m <= n."""
    total = scale // q
    for m in range(n // 6 + 1, n + 1):
        if m % q:
            d = alpha_den.get(n // m)
            if d:
                total += scale // (d * m)
    return total


def error_terms(n):
    """(E1(n), E2(n)) of the Lean tail bound (exact floor-based error terms)."""
    e1 = Fr(1, n - 1) + Fr(1, 2) * Fr(2, n - 2) + Fr(1, 6) * Fr(3, n - 3) + Fr(1, 6) * Fr(4, n - 4)
    e2 = Fr(1, n // 2) + Fr(1, 2) * Fr(1, n // 3) + Fr(1, 6) * Fr(1, n // 4) + Fr(1, 6) * Fr(1, n // 5)
    return e1, e2


def tail_bound(q, n, s4=S4_HI):
    """1/q + (1-1/q)(S4 + E1(n)) + E2(n) (exact)."""
    e1, e2 = error_terms(n)
    return Fr(1, q) + (1 - Fr(1, q)) * (s4 + e1) + e2


def lcm(a, b):
    return a // math.gcd(a, b) * b


def is_lcm_free(n, subset):
    for i, a in enumerate(subset):
        for b in subset[i + 1:]:
            if lcm(a, b) <= n:
                return False
    return True


LAYER_LOG = {1: (2, 1), 2: (3, 2), 3: (4, 3), 4: (5, 4), 5: (6, 5), 6: (7, 6)}


def layer_constraints(Q):
    """Rows of the layer LP: row j lists (i, coefficient) of sum_k alpha_{floor(j/k)} / k."""
    rows = []
    for j in range(1, Q + 1):
        agg = {}
        for k in range(1, j + 1):
            agg[j // k] = agg.get(j // k, Fr(0)) + Fr(1, k)
        rows.append(sorted(agg.items()))
    return rows


def dual_objective(y, Q):
    """((LB, UB), bad) for the explicit rational dual vector q_j = y[j][0] of the layer LP of order Q.

    The LP is  min sum_i alpha_i * l_i  s.t.  (A alpha)_j >= 1 for j <= Q, alpha >= 0,  with row j
    of A given by layer_constraints(Q) and l_i = ln((i+1)/i).  y maps j to a rigorous enclosure
    [y[j][0], y[j][1]] (exact rationals) of a symbolic dual point.  The rounded-down vector q is
    self-certifying: q >= 0 and (A^T q)_i <= lo_i for every i, where lo_i is a rigorous lower bound
    on l_i, imply  sum_i alpha_i l_i >= (A^T q)^T alpha >= sum_j q_j  for every feasible alpha, so
    LB = sum_j q_j is a certified lower bound on the LP optimum.  Every comparison here is an exact
    rational inequality; no interval tolerance is used."""
    rows = layer_constraints(Q)
    bad = []
    for j in range(1, Q + 1):
        if y[j][0] < 0:
            bad.append("dual multiplier q_%d < 0 (%s)" % (j, fmt(y[j][0])))
    for i in range(1, Q + 1):
        lhs = Fr(0)
        for j, row in enumerate(rows, start=1):
            for ii, coef in row:
                if ii == i:
                    lhs += y[j][0] * coef
        lo_i, _hi_i = ln_ratio_bounds(*LAYER_LOG[i])
        if lhs > lo_i:
            bad.append("dual constraint for alpha_%d: (A^T q)_i = %s > ln(%d/%d) lower bound %s"
                       % (i, fmt(lhs, 15), *LAYER_LOG[i], fmt(lo_i, 15)))
    lb = sum(v[0] for v in y.values())
    ub = sum(v[1] for v in y.values())
    return (lb, ub), bad


# ----------------------------------------------------------------------------------------------
# C8  compact modular window certificate for q = 7 (design check; not in the Lean build)
# ----------------------------------------------------------------------------------------------
CERT7_Q, CERT7_N = 7, 420
CERT7 = {  # (layer floor(n/m), gcd(m, 420)) -> coefficient c of w(m) = c / m   (38 nonzero of 72)
    (1, 1): Fr(1), (1, 2): Fr(1), (1, 3): Fr(1), (1, 4): Fr(1), (1, 5): Fr(1), (1, 6): Fr(3, 2),
    (1, 10): Fr(4, 3), (1, 12): Fr(3, 2), (1, 15): Fr(1), (1, 20): Fr(40, 27), (1, 30): Fr(35, 24),
    (1, 60): Fr(3, 2),
    (2, 1): Fr(1, 2), (2, 2): Fr(1, 2), (2, 3): Fr(1, 4), (2, 4): Fr(1, 2), (2, 5): Fr(1, 3),
    (2, 6): Fr(1, 4), (2, 10): Fr(7, 27), (2, 12): Fr(1, 4), (2, 15): Fr(13, 48), (2, 20): Fr(7, 27),
    (2, 30): Fr(1, 4), (2, 60): Fr(1, 4),
    (3, 1): Fr(1, 6),
    (4, 1): Fr(1, 6), (4, 3): Fr(1, 6), (4, 5): Fr(1, 6), (4, 10): Fr(1, 72), (4, 15): Fr(1, 6),
    (4, 30): Fr(1, 72),
    (6, 1): Fr(13, 60), (6, 2): Fr(3, 20), (6, 3): Fr(11, 120), (6, 4): Fr(13, 108), (6, 5): Fr(13, 135),
    (6, 10): Fr(4, 135), (6, 15): Fr(11, 120),
}
CERT7_RANGE = (201, 5040)       # exact mass range (full mode)


def cert_cover(c, q, N):
    """Exact minimum of the coverage sum over every admissible type (j, g), j < q, q !| g, g | N."""
    worst = (None, None, None)
    for j in range(1, q):
        for g in (d for d in range(1, N + 1) if N % d == 0 and d % q):
            s = sum((c.get((j // k, math.gcd(k * g, N)), Fr(0)) / k for k in range(1, j + 1)), Fr(0))
            if worst[2] is None or s < worst[2]:
                worst = (j, g, s)
    return worst


def cert_mass(c, n, q, N):
    """Exact total mass of the modular window certificate at n (direct O(n) evaluation)."""
    tot = Fr(0)
    for m in range(n // q + 1, n + 1):
        if m % q:
            tot += c.get((n // m, math.gcd(m, N)), Fr(0)) / m
    return tot


def cert_mass_all(c, n_lo, n_hi, q, N):
    """Exact masses for every n in [n_lo, n_hi] by incremental updates (exact, same value as cert_mass)."""
    tot = cert_mass(c, n_lo, q, N)
    out = {n_lo: tot}
    for n in range(n_lo, n_hi):
        w_prev, w_new = n // q, (n + 1) // q
        if w_new != w_prev:                       # the lowest element leaves the window
            m = w_prev + 1
            if m % q and m <= n:
                tot -= c.get((n // m, math.gcd(m, N)), Fr(0)) / m
        for m in (d for d in range(2, n + 2) if (n + 1) % d == 0 and d >= w_new + 1 and d <= n):
            tot += (c.get(((n + 1) // m, math.gcd(m, N)), Fr(0)) - c.get((n // m, math.gcd(m, N)), Fr(0))) / m
        if (n + 1) % q:
            tot += c.get((1, math.gcd(n + 1, N)), Fr(0)) / (n + 1)
        out[n + 1] = tot
    return out


def run_all_checks(mut=None, fast=False):
    """Run every check.  `mut` is a dict of planted mutations (None == none).  Returns (fails, stats)."""
    mut = mut or {}
    fails, stats, notes = [], {}, []
    alpha = dict(ALPHA)
    if mut.get("break_alpha3"):
        alpha[3] = Fr(1, 7)
    qs_fin = (5, 6) if fast else (2, 3, 4, 5, 6)
    n_fin_hi = 400 if fast else N_FIN_HI
    slack_min = 9000 if mut.get("tight_finite") else 0
    n_tail = 600 if mut.get("premature_tail") else N_TAIL
    qs_tail = (2,) if mut.get("premature_tail") else (2, 3, 4, 5, 6)
    ln360_cap = Fr(58860, 10000) if mut.get("weak_log_const") else LN360_HI
    e1_cap = Fr(3, 1000) if mut.get("skip_round_cap") else E1_CAP
    e2_cap = E2_CAP
    # ---- C3 (a): rigorous logarithm bound used by the Lean constant ----
    ln_lo, ln_hi = ln_bounds(360)
    if not ln_hi < ln360_cap:
        fails.append("C3 ln 360: rigorous upper bound %s is not < %s" % (fmt(ln_hi, 15), fmt(ln360_cap)))
    stats["ln360_lo"] = fmt(ln_lo, 15)
    stats["ln360_hi"] = fmt(ln_hi, 15)
    stats["S4_ln360_over_6"] = fmt(ln_hi / 6, 15)
    stats["S4_lean_upper_5_8865_over_6"] = fmt(S4_HI, 15)
    # ---- C1: coverage ----
    cov = {}
    for j in range(1, 6):
        c = coverage(alpha, j)
        cov[j] = c
        if c < 1:
            fails.append("C1 coverage: c_%d = %s = %s is below 1" % (j, c, fmt(c)))
    stats["coverage_c1_to_c5"] = " · ".join("c_%d = %s = %s" % (j, cov[j], fmt(cov[j], 12)) for j in range(1, 6))
    # ---- C2: finite range (rounded certificate) ----
    worst = (-1, None, None)
    per_q = {}
    for q in qs_fin:
        wq = (-1, None)
        for n in range(N_FIN_LO, n_fin_hi + 1):
            t = win_check(q, n, D)
            if t > wq[0]:
                wq = (t, n)
            if t > worst[0]:
                worst = (t, q, n)
            if not t < D - slack_min:
                fails.append("C2 finite: winCheck(%d, %d) = %d is not < %d" % (q, n, t, D - slack_min))
        per_q[q] = wq
    stats["finite_max_rounded_total"] = worst[0]
    stats["finite_max_at"] = "q=%s n=%s" % (worst[1], worst[2])
    stats["finite_slack"] = D - worst[0]
    for q in qs_fin:
        stats["finite_max_rounded_q%d" % q] = "%d at n=%d" % per_q[q]
    # exact argmax of the real-valued bound and the float differential at the extremal points
    scan_hi = 300 if fast else 500
    for q in qs_fin:
        bx = max(((window_bound(q, n, alpha), n) for n in range(N_FIN_LO, scan_hi + 1)))
        stats["exact_max_B_q%d" % q] = "%s at n=%d" % (fmt(bx[0]), bx[1])
        stats["limit_q%d" % q] = fmt(1 - (1 - Fr(1, q)) * (1 - ln_hi / 6))
        if bx[0] >= 1 and not mut.get("break_alpha3"):
            fails.append("C7 exact: window bound for q=%d reaches %s at n=%d (>= 1)" % (q, fmt(bx[0]), bx[1]))
        rounded = Fr(win_check(q, bx[1], D), D)
        if not bx[0] <= rounded:
            fails.append("C7 rounding: rounded certificate %s is below the exact bound %s at (%d,%d)"
                         % (rounded, fmt(bx[0]), q, bx[1]))
        if float(rounded - bx[0]) > 0.0015:
            fails.append("C7 rounding: rounding loss %s too large at (%d,%d)" % (fmt(rounded - bx[0]), q, bx[1]))
    # exact argmax over the WHOLE decide range for the two q whose window mass Lean checks by `decide`
    # (q in {2, 3, 4} is routed through SmallMin.lean).  One common integer scale, exact; cross-checked
    # against the Fraction evaluation at the ends, the middle, and the maximiser.
    alpha_den = {i: v.denominator for i, v in alpha.items() if v}
    scale = 1
    for d in alpha_den.values():
        scale = scale * d // math.gcd(scale, d)
    for m in range(1, N_FIN_HI + 1):
        scale = scale * m // math.gcd(scale, m)
    for q in (5, 6):
        mx = max(((window_bound_scaled(q, n, alpha_den, scale), n) for n in range(N_FIN_LO, n_fin_hi + 1)))
        stats["exact_max_B_q%d_full" % q] = "%s at n=%d" % (fmt(Fr(mx[0], scale)), mx[1])
        if mx[0] >= scale:
            fails.append("C7 exact: window bound for q=%d reaches %s at n=%d over the decide range (>= 1)"
                         % (q, fmt(Fr(mx[0], scale)), mx[1]))
        for n in sorted({N_FIN_LO, (N_FIN_LO + n_fin_hi) // 2, n_fin_hi, mx[1]}):
            if Fr(window_bound_scaled(q, n, alpha_den, scale), scale) != window_bound(q, n, alpha):
                fails.append("C7 scaled: integer-scaled window bound differs from the Fraction bound at (%d,%d)" % (q, n))
    # ---- C3: tail ----
    tail_vals = {}
    for q in qs_tail:
        t = tail_bound(q, n_tail)
        tail_vals[q] = t
        if not t < 1:
            fails.append("C3 tail: tail(%d, %d) = %s is not < 1" % (q, n_tail, fmt(t, 9)))
    for q in qs_tail:
        stats["tail_q%d_at_n%d" % (q, n_tail)] = fmt(tail_vals[q], 12)
    if not E1_CONST < e1_cap:
        fails.append("C3 tail: E1 constant %s is not < its Lean cap %s" % (fmt(E1_CONST), fmt(e1_cap)))
    if not E2_CONST < e2_cap:
        fails.append("C3 tail: E2 constant %s is not < its Lean cap %s" % (fmt(E2_CONST), fmt(e2_cap)))
    env = 400 if fast else 3000
    for n in range(N_TAIL, N_TAIL + env):
        e1, e2 = error_terms(n)
        if not (e1 <= E1_CONST and e2 <= E2_CONST):
            fails.append("C3 tail: error terms at n=%d exceed the n=1001 constants" % n)
    for q in (2, 3, 4, 5, 6):
        final = Fr(1, q) + (1 - Fr(1, q)) * (S4_HI + e1_cap) + e2_cap
        stats["lean_tail_final_q%d" % q] = fmt(final, 12)
        if not final < 1:
            fails.append("C3 tail: Lean final constant for q=%d is %s, not < 1" % (q, fmt(final, 9)))
    # ---- C4 / C5: layer LP optimality and barrier ----
    ell = {i: ln_ratio_bounds(*LAYER_LOG[i]) for i in range(1, 7)}
    # C4: dual feasible y for Q = 5 (y_5 = 0)
    y5 = {5: (Fr(0), Fr(0))}
    y5[3] = ell[3]
    y5[4] = ell[4]
    y5[2] = (ell[2][0] - ell[4][1] / 2, ell[2][1] - ell[4][0] / 2)
    y5[1] = (ell[1][0] - y5[2][1] / 2 - Fr(5, 6) * y5[3][1] - Fr(7, 12) * y5[4][1],
             ell[1][1] - y5[2][0] / 2 - Fr(5, 6) * y5[3][0] - Fr(7, 12) * y5[4][0])
    obj5, bad5 = dual_objective(y5, 5)
    fails.extend("C4 optimal: " + b for b in bad5)
    # primal objective of alpha: ln 2 + (1/2) ln(3/2) + (1/6) ln(4/3) + (1/6) ln(5/4) = ln 360 / 6
    if alpha == ALPHA:
        p_lo = (ell[1][0] + ell[2][0] / 2 + ell[3][0] / 6 + ell[4][0] / 6)
        p_hi = (ell[1][1] + ell[2][1] / 2 + ell[3][1] / 6 + ell[4][1] / 6)
        t_lo, t_hi = ln_lo / 6, ln_hi / 6
        if not (abs(p_lo - t_lo) < Fr(1, 10**25) and abs(p_hi - t_hi) < Fr(1, 10**25)):
            fails.append("C4 optimal: alpha objective is not ln(360)/6")
        # optimality: the certified dual lower bound LB (exact) must meet the primal value of alpha,
        # i.e. p_hi - LB is at most the width of the rigorous log bounds
        if not (p_hi - Fr(1, 10**25) <= obj5[0] <= p_hi + Fr(1, 10**25)):
            fails.append("C4 optimal: dual lower bound %s does not meet the primal value %s of alpha"
                         % (fmt(obj5[0]), fmt(p_hi)))
        stats["T5_optimum"] = fmt(p_lo, 15)
    else:
        fails.append("C4 optimal: alpha is not the certified optimal vector")
    # C5: Q = 6 barrier: alpha6 feasible with value T5 + (2/15) ln(7/6); dual meets it; value > 1
    alpha6 = {1: Fr(1), 2: Fr(1, 2), 3: Fr(1, 6), 4: Fr(1, 6), 5: Fr(0), 6: Fr(2, 15)}
    rows6 = layer_constraints(6)
    for j, row in enumerate(rows6, start=1):
        c = sum((alpha6[i] * coef for i, coef in row), Fr(0))
        if c < 1:
            fails.append("C5 barrier: alpha6 violates coverage at j=%d (%s < 1)" % (j, fmt(c)))
    y6 = {5: (Fr(0), Fr(0))}
    y6[6] = ell[6]
    y6[3] = (ell[3][0] - y6[6][1] / 2, ell[3][1] - y6[6][0] / 2)
    y6[4] = ell[4]
    # constraint j = 6 reads alpha_6 + alpha_3/2 + alpha_2/3 + alpha_1*(1/4+1/5+1/6), so
    # alpha_2: y_2 + y_4/2 + y_6/3 = ell_2  and  alpha_1 carries (37/60) y_6 from j = 6.
    y6[2] = (ell[2][0] - ell[4][1] / 2 - y6[6][1] / 3, ell[2][1] - ell[4][0] / 2 - y6[6][0] / 3)
    c16 = Fr(23, 60) if mut.get("break_dual") else Fr(37, 60)
    y6[1] = (ell[1][0] - y6[2][1] / 2 - Fr(5, 6) * y6[3][1] - Fr(7, 12) * y6[4][1] - c16 * y6[6][1],
             ell[1][1] - y6[2][0] / 2 - Fr(5, 6) * y6[3][0] - Fr(7, 12) * y6[4][0] - c16 * y6[6][0])
    if mut.get("deflate_dual"):
        y6 = {j: (v[0] * Fr(9, 10), v[1] * Fr(9, 10)) for j, v in y6.items()}
    obj6, bad6 = dual_objective(y6, 6)
    fails.extend("C5 barrier: " + b for b in bad6)
    # the certified dual lower bound LB (exact) must meet the primal value of alpha6 (T5 + (2/15) ln(7/6))
    p6_lo = (ell[1][0] + ell[2][0] / 2 + ell[3][0] / 6 + ell[4][0] / 6 + Fr(2, 15) * ell[6][0])
    p6_hi = (ell[1][1] + ell[2][1] / 2 + ell[3][1] / 6 + ell[4][1] / 6 + Fr(2, 15) * ell[6][1])
    if not (p6_hi - Fr(1, 10**25) <= obj6[0] <= p6_hi + Fr(1, 10**25)):
        fails.append("C5 barrier: dual lower bound %s does not meet the primal value %s of alpha6"
                     % (fmt(obj6[0]), fmt(p6_hi)))
    cond7 = Fr(1, 7) + Fr(6, 7) * obj6[0]
    stats["T6_optimum_layer_lp"] = "%.9f..%.9f" % (float(obj6[0]), float(obj6[1]))
    stats["q7_conditioned_layer_bound"] = fmt(cond7, 12)
    if mut.get("extend_q7"):
        # planted claim: the (optimal) layer-constant window bound for q = 7 is < 1
        if not cond7 < 1:
            fails.append("C5 barrier: claimed layer bound for q = 7 is %s, not < 1 (layer weights stop at q = 6)"
                         % fmt(cond7, 12))
    else:
        if not obj6[0] > 1:
            fails.append("C5 barrier: optimal layer LP value for Q=6 is not > 1 (%s)" % fmt(obj6[0], 12))
        if not cond7 > 1:
            fails.append("C5 barrier: conditioned layer bound 1/7 + (6/7) T6 is not > 1 (%s)" % fmt(cond7, 12))
    # ---- C8: compact certificate for q = 7 ----
    c7 = dict(CERT7)
    if mut.get("break_cert7"):
        c7[(6, 1)] = Fr(0)
    j7, g7, cov7 = cert_cover(c7, CERT7_Q, CERT7_N)
    stats["cert7_min_coverage"] = "%s at type (j=%s, g=%s)" % (fmt(cov7, 12), j7, g7)
    if cov7 < 1:
        fails.append("C8 cert7: coverage %s < 1 at type (j=%s, g=%s)" % (fmt(cov7, 12), j7, g7))
    r_lo, r_hi = (201, 420) if fast else CERT7_RANGE
    masses = cert_mass_all(c7, r_lo, r_hi, CERT7_Q, CERT7_N)
    n_max = max(masses, key=lambda k: masses[k])
    stats["cert7_range"] = "[%d, %d]" % (r_lo, r_hi)
    stats["cert7_max_bound"] = "%s at n=%d" % (fmt(Fr(1, CERT7_Q) + masses[n_max], 12), n_max)
    stats["cert7_bound_at_%d" % r_hi] = fmt(Fr(1, CERT7_Q) + masses[r_hi], 12)
    ceiling = Fr(988, 1000) if mut.get("tight_cert7") else Fr(1)
    for n, v in masses.items():
        if not Fr(1, CERT7_Q) + v < ceiling:
            fails.append("C8 cert7: 1/7 + mass at n=%d is %s, not < %s" % (n, fmt(Fr(1, CERT7_Q) + v, 9), fmt(ceiling, 9)))
            break
    for n in (r_lo, (r_lo + r_hi) // 2, r_hi):
        if cert_mass(c7, n, CERT7_Q, CERT7_N) != masses[n]:
            fails.append("C8 cert7: incremental mass differs from direct evaluation at n=%d" % n)
    if mut.get("shift_cert7") and cert_mass_all({k: (v if k[0] != 1 else v + Fr(1, 1000)) for k, v in c7.items()},
                                                r_lo, r_lo + 60, CERT7_Q, CERT7_N)[r_lo + 60] == masses[r_lo + 60]:
        fails.append("C8 cert7: inflated layer-1 coefficients did not change the mass (differential check failed)")
    # ---- C6: brute force over all subsets of [1, n] ----
    nmax = 10 if fast else 13
    tested = 0
    cache = {}
    for n in range(2, nmax + 1):
        universe = list(range(1, n + 1))
        for mask in range(1 << n):
            subset = [universe[i] for i in range(n) if mask >> i & 1]
            qs = [a for a in subset if a <= 6]
            if not qs or not is_lcm_free(n, subset):
                continue
            q = qs[0]
            total = sum((Fr(1, a) for a in subset), Fr(0))
            key = (q, n)
            if key not in cache:
                cache[key] = window_bound(q, n, alpha)
            if total > cache[key]:
                fails.append("C6 brute: n=%d A=%s: sum %s exceeds window bound %s"
                             % (n, subset, fmt(total), fmt(cache[key])))
            for a in subset:
                if a != q:
                    if not 6 * a > n:
                        fails.append("C6 brute: n=%d A=%s: element %d is not > n/6" % (n, subset, a))
                    if not all((k * a) % q for k in range(1, n // a + 1)):
                        fails.append("C6 brute: n=%d A=%s: q=%d divides a multiple of %d below n" % (n, subset, q, a))
            tested += 1
    tested7 = 0
    for n in range(7, nmax + 1):
        universe = list(range(1, n + 1))
        for mask in range(1 << n):
            subset = [universe[i] for i in range(n) if mask >> i & 1]
            if 7 not in subset or not is_lcm_free(n, subset):
                continue
            key = (7, n)
            if key not in cache:
                cache[key] = Fr(1, 7) + cert_mass(c7, n, CERT7_Q, CERT7_N)
            total = sum((Fr(1, a) for a in subset), Fr(0))
            if total > cache[key]:
                fails.append("C6 brute q=7: n=%d A=%s: sum %s exceeds the modular window bound %s"
                             % (n, subset, fmt(total), fmt(cache[key])))
            tested7 += 1
    stats["brute_instances_q7"] = tested7
    stats["brute_instances"] = tested
    stats["brute_nmax"] = nmax
    # ---- C7: float-vs-exact differential at fixed points ----
    diffs = []
    for q, n in ((5, 203), (6, 221), (2, 253), (6, 999)):
        exact = window_bound(q, n, alpha)
        flt = 1.0 / q
        for m in range(n // 6 + 1, n + 1):
            if m % q and n // m in alpha:
                flt += float(alpha[n // m]) / m
        diffs.append(abs(flt - float(exact)))
        if not abs(flt - float(exact)) < 1e-12:
            fails.append("C7 float: float/exact mismatch at (%d,%d): %r vs %s" % (q, n, flt, fmt(exact)))
    stats["float_diff_max"] = "%.2e" % max(diffs)
    return fails, stats


PLANTS = [
    ("tight_finite", "tighten the finite certificate: require winCheck(5,n) < D - 9000 (bound 0.991)"),
    ("break_alpha3", "replace alpha_3 = 1/6 by 1/7 (breaks the coverage c_3 >= 1)"),
    ("premature_tail", "claim the analytic tail for q = 2 already at n = 600"),
    ("weak_log_const", "use 5.8860 as the upper bound for ln 360 (below its true value)"),
    ("skip_round_cap", "use 3/1000 as the cap for E1 (below its true value 0.003172)"),
    ("extend_q7", "claim the optimal layer-constant window bound for q = 7 is < 1"),
    ("break_cert7", "zero the certificate coefficient c_{6,1} of the compact q = 7 certificate (breaks coverage)"),
    ("tight_cert7", "tighten the compact q = 7 certificate bound to 0.988 (the true maximum is above it)"),
    ("break_dual", "mis-state the alpha_1 row of the Q = 6 dual identity (23/60 instead of 37/60): the rounded-down dual vector violates A^T q <= l"),
    ("deflate_dual", "scale the Q = 6 dual vector by 9/10 (still feasible): its certified lower bound 0.9 T6 is not > 1, so the barrier is no longer certified"),
]


def main(argv):
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true", help="plant mutations; exit 10 if all are caught")
    ap.add_argument("--self-test-control", action="store_true", help="unmutated control; exit 0")
    ap.add_argument("--constants", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "constants.json"),
                    help="where the main run writes its constants manifest (default: constants.json beside this script)")
    args = ap.parse_args(argv)
    if args.self_test_control:
        base_fails, _ = run_all_checks(None, fast=True)
        if base_fails:
            for line in base_fails:
                print("SELFTEST_BASELINE_FAIL: %s" % line)
            return 1
        print("CONTROL_OK: unmutated baseline passes")
        return 0
    if args.self_test:
        base_fails, _ = run_all_checks(None, fast=True)
        if base_fails:
            for line in base_fails:
                print("SELFTEST_BASELINE_FAIL: %s" % line)
            return 1
        caught = 0
        for key, desc in PLANTS:
            p_fails, _ = run_all_checks({key: True}, fast=True)
            if p_fails:
                caught += 1
                print("VIOLATION: plant=%s (%s) -> %s" % (key, desc, p_fails[0]))
            else:
                print("SELFTEST_MISS: plant=%s (%s) was not detected" % (key, desc))
        restored_fails, _ = run_all_checks(None, fast=True)
        if restored_fails:
            print("CONTROL_FAIL: restored control failed: %s" % restored_fails[0])
            return 1
        print("CONTROL_OK: restored control passes after %d/%d planted violations" % (caught, len(PLANTS)))
        if caught != len(PLANTS):
            return 1
        return 10
    print("Gate 0 verifier: window packing for Erdos #542 (min A = 5, min A = 6) -- exact arithmetic")
    fails, stats = run_all_checks(None, fast=False)
    print("rigorous ln(360) in [%s, %s]; S4 = ln(360)/6 = %s; Lean upper constant 5.8865/6 = %s"
          % (stats["ln360_lo"], stats["ln360_hi"], stats["S4_ln360_over_6"], stats["S4_lean_upper_5_8865_over_6"]))
    print("C1 coverage c_1..c_5 = %s" % stats["coverage_c1_to_c5"])
    print("C2 finite range [%d, %d]: max rounded total %d (slack %d) at %s"
          % (N_FIN_LO, N_FIN_HI, stats["finite_max_rounded_total"], stats["finite_slack"], stats["finite_max_at"]))
    for q in (2, 3, 4, 5, 6):
        print("    q=%d exact max B over [201,500] = %s; limit 1/q+(1-1/q)S4 = %s; Lean tail final at n>=%d = %s"
              % (q, stats["exact_max_B_q%d" % q], stats["limit_q%d" % q], N_TAIL, stats["lean_tail_final_q%d" % q]))
    print("C3 tail at n = %d: %s" % (N_TAIL, ", ".join("q%d=%s" % (q, stats["tail_q%d_at_n%d" % (q, N_TAIL)]) for q in (2, 3, 4, 5, 6))))
    print("C4 layer LP optimum for Q <= 5 (alpha optimal): %s = ln(360)/6" % stats["T5_optimum"])
    print("C5 barrier: optimal layer LP for Q = 6 is %s; conditioned bound for q = 7 is %s > 1"
          % (stats["T6_optimum_layer_lp"], stats["q7_conditioned_layer_bound"]))
    print("C6 brute force: %d (q, A) instances over all subsets of [1,%d]; %d further instances with 7 in A"
          % (stats["brute_instances"], stats["brute_nmax"], stats["brute_instances_q7"]))
    print("C8 compact q = 7 certificate (72 params, N = 420): min coverage %s; max 1/7 + mass over %s = %s; at n = %d: %s"
          % (stats["cert7_min_coverage"], stats["cert7_range"], stats["cert7_max_bound"],
             int(stats["cert7_range"].strip("[]").split(",")[1]), stats["cert7_bound_at_%d" % int(stats["cert7_range"].strip("[]").split(",")[1])]))
    print("C7 float-vs-exact max difference %s" % stats["float_diff_max"])
    if fails:
        for line in fails:
            print("FAIL: %s" % line)
        print("RESULT: FAIL (%d failures)" % len(fails))
        return 1
    manifest = dict(stats)
    with open(os.path.abspath(__file__), "rb") as fh:
        manifest["script_sha256"] = hashlib.sha256(fh.read()).hexdigest()
    manifest["script"] = os.path.basename(os.path.abspath(__file__))
    with open(args.constants, "w") as fh:
        json.dump(manifest, fh, indent=2, sort_keys=True)
        fh.write("\n")
    print("CONSTANTS_JSON " + json.dumps(manifest, sort_keys=True))
    print("RESULT: PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
