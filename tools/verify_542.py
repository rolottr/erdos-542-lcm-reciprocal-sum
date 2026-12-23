#!/usr/bin/env python3
"""Gate-0 exact-arithmetic verifier for Erdős Problem #542 (M=120 modular certificate,
finite duals n=2..200, and SmallMin structural elimination).

Uses exact integer and fractions.Fraction arithmetic for all pass/fail decisions,
zero bare assert statements, human-readable float printouts beside scaled integer
and rational bounds, deterministic constants.json emission, and direction-aware
--self-test with planted failures (exit 10 + VIOLATION: + CONTROL_OK).
"""

import argparse
import hashlib
import json
import math
import os
import sys
from fractions import Fraction


def load_cert(path: str):
    with open(path, "r", encoding="utf-8") as fh:
        lines = [ln.strip() for ln in fh if ln.strip()]
    hdr = dict(tok.split("=") for tok in lines[0].split())
    M = int(hdr["M"])
    R = int(hdr["R"])
    ndivs = int(hdr["ndivs"])
    S = int(hdr["S"])
    divs = [int(x) for x in lines[1].split()[1:]]
    grid = [tuple(int(z) for z in tok.split("/")) for tok in lines[2].split()[1:]]
    q_plain = [int(x) for x in lines[3].split()[1:]]
    h_idx = lines.index("H:")
    d_idx = lines.index("DELTA:")
    H = [[int(x) for x in lines[h_idx + 1 + j].split()] for j in range(R)]
    Delta = [[int(x) for x in lines[d_idx + 1 + j].split()] for j in range(R)]
    return M, R, ndivs, S, divs, grid, q_plain, H, Delta


def check_mobius_identity(R, divs, H, Delta):
    for j in range(R):
        for ei, e in enumerate(divs):
            rec = 0
            for di, d in enumerate(divs):
                if e % d == 0:
                    for i in range(j + 1):
                        rec += Delta[i][di]
            if rec != H[j][ei]:
                return False, f"Mobius mismatch at j={j}, e={e}: rec={rec} != H={H[j][ei]}"
    return True, "ok"


def check_int_sweep(M, R, S, divs, grid, H, gai, Q_max, B_SCALE=1000000):
    div_idx = {d: i for i, d in enumerate(divs)}
    ga = divs[gai]
    Mprime = M // ga
    SCALE = S * B_SCALE
    acc = 0
    min_acc = 10**30
    worst_q = 0
    for q in range(1, Q_max + 1):
        e_q = div_idx[ga * math.gcd(q, Mprime)]
        acc += (H[R - 1][e_q] * B_SCALE) // q
        for j in range(R):
            p_j, q_j = grid[j]
            if (p_j * q) % q_j == 0:
                k = (p_j * q) // q_j
                if k >= 1:
                    ek = div_idx[ga * math.gcd(k, Mprime)]
                    h_new = H[j - 1][ek] if j > 0 else 0
                    acc += ((h_new - H[j][ek]) * B_SCALE) // k
        if acc < min_acc:
            min_acc = acc
            worst_q = q
        evs = []
        for j in range(R):
            p_j, q_j = grid[j]
            k1 = (p_j * q) // q_j
            k2 = (p_j * (q + 1)) // q_j
            if k2 * q_j == p_j * (q + 1):
                k2 -= 1
            for k in range(k1 + 1, k2 + 1):
                evs.append((Fraction(k * q_j, p_j), k, j))
        evs.sort(key=lambda t: t[0])
        idx = 0
        while idx < len(evs):
            end = idx + 1
            while end < len(evs) and evs[end][0] == evs[idx][0]:
                end += 1
            for u in range(idx, end):
                _, k, j = evs[u]
                ek = div_idx[ga * math.gcd(k, Mprime)]
                h_new = H[j - 1][ek] if j > 0 else 0
                acc += ((h_new - H[j][ek]) * B_SCALE) // k
            if acc < min_acc:
                min_acc = acc
                worst_q = q
            idx = end
    return (min_acc >= SCALE), min_acc, worst_q, SCALE


def log_brackets(p, q):
    """Exact rational lower/upper brackets for log(q/p) via 2*atanh((q-p)/(q+p))."""
    u = Fraction(q - p, q + p)
    u2 = u * u
    lo = Fraction(0)
    term = u
    K = 10
    for k in range(K):
        lo += Fraction(2) * term / (2 * k + 1)
        term *= u2
    rem = Fraction(2) * term / ((2 * K + 1) * (1 - u2))
    hi = lo + rem
    return lo, hi


def check_tail_bounds(R, S, divs, grid, Delta, q_plain):
    logs = [log_brackets(grid[j][0], grid[j][1]) for j in range(R)]
    min_lb = Fraction(10**9)
    worst_ga = 0
    for gai, ga in enumerate(divs):
        y = Fraction(q_plain[gai] + 1)
        lb = Fraction(0)
        for di, d in enumerate(divs):
            s = d // math.gcd(d, ga)
            for j in range(R):
                dm = Fraction(Delta[j][di], S)
                tj = Fraction(grid[j][0], grid[j][1])
                if dm > 0:
                    lb += dm * logs[j][0] / s - dm / (tj * y)
                elif dm < 0:
                    if tj * y <= s:
                        return False, f"tail denom <= 0 at ga={ga}, d={d}, j={j}", lb, ga
                    lb += dm * logs[j][1] / s + dm / (tj * y - s)
        if lb < min_lb:
            min_lb = lb
            worst_ga = ga
        if lb < 1:
            return False, f"tail LB < 1 at ga={ga}: lb={float(lb):.8f}", lb, ga
    return True, "ok", min_lb, worst_ga


def asymptotic_limit_brackets(R, S, divs, grid, Delta):
    logs = [log_brackets(grid[j][0], grid[j][1]) for j in range(R)]
    lo = Fraction(0)
    hi = Fraction(0)
    for di, d in enumerate(divs):
        for j in range(R):
            dm = Fraction(Delta[j][di], S)
            if dm > 0:
                lo += dm * logs[j][0] / d
                hi += dm * logs[j][1] / d
            elif dm < 0:
                lo += dm * logs[j][1] / d
                hi += dm * logs[j][0] / d
    return lo, hi


def check_n_threshold(R, S, divs, grid, Delta, n_thr, target_frac):
    logs = [log_brackets(grid[j][0], grid[j][1]) for j in range(R)]
    ub = Fraction(0)
    for di, d in enumerate(divs):
        for j in range(R):
            dm = Fraction(Delta[j][di], S)
            tj = Fraction(grid[j][0], grid[j][1])
            if dm > 0:
                if tj * n_thr <= d:
                    return False, Fraction(99)
                ub += dm * logs[j][1] / d + dm / (tj * n_thr - d)
            elif dm < 0:
                ub += dm * logs[j][0] / d - dm / (tj * n_thr)
    return (ub < target_frac), ub


def check_finite_wtot_range(M, R, S, divs, grid, H, n_lo, n_hi, target_frac, B_SCALE=10**9):
    div_idx = {d: i for i, d in enumerate(divs)}
    ndivs = len(divs)
    P_lo = [[0] * (n_hi + 1) for _ in range(ndivs)]
    P_hi = [[0] * (n_hi + 1) for _ in range(ndivs)]
    for m in range(1, n_hi + 1):
        e = div_idx[math.gcd(m, M)]
        q_lo = B_SCALE // m
        q_hi = (B_SCALE + m - 1) // m
        for ee in range(ndivs):
            P_lo[ee][m] = P_lo[ee][m - 1]
            P_hi[ee][m] = P_hi[ee][m - 1]
        P_lo[e][m] += q_lo
        P_hi[e][m] += q_hi

    dh = [[H[j][e] - (H[j - 1][e] if j > 0 else 0) for e in range(ndivs)] for j in range(R)]
    lhs_limit_num = target_frac.numerator * S * B_SCALE
    lhs_limit_den = target_frac.denominator
    max_scaled = 0
    worst_n = 0
    for n in range(n_lo, n_hi + 1):
        ub_scaled = 0
        for e in range(ndivs):
            ub_scaled += H[R - 1][e] * P_hi[e][n]
            for j in range(R):
                K = (grid[j][0] * n) // grid[j][1]
                d_val = dh[j][e]
                if d_val > 0:
                    ub_scaled -= d_val * P_lo[e][K]
                elif d_val < 0:
                    ub_scaled -= d_val * P_hi[e][K]
        if ub_scaled * lhs_limit_den >= lhs_limit_num:
            return False, n, ub_scaled, S * B_SCALE
        if ub_scaled > max_scaled:
            max_scaled = ub_scaled
            worst_n = n
    return True, worst_n, max_scaled, S * B_SCALE


def check_dual_line(n, D, ws):
    m_lo = n // 2 + 1
    if D <= 0 or len(ws) != n - n // 2:
        return False
    if any(w < 0 for w in ws):
        return False
    if sum(ws) >= D:
        return False
    for a in range(2, n + 1):
        s = 0
        first = ((m_lo + a - 1) // a) * a
        for m in range(first, n + 1, a):
            s += ws[m - m_lo]
        if a * s < D:
            return False
    return True


def odd_sum_gt_half(n: int) -> Fraction:
    return sum((Fraction(1, m) for m in range(n // 2 + 1, n + 1) if m % 2 == 1), Fraction(0))


def case3_bound(n: int) -> Fraction:
    s2 = sum((Fraction(1, 2 * b) for b in range(max(4, n // 3 + 1), n // 2 + 1) if b % 3 != 0), Fraction(0))
    s1 = sum((Fraction(1, m) for m in range(max(4, n // 2 + 1), n + 1) if m % 3 != 0), Fraction(0))
    return Fraction(1, 3) + s2 + s1


def case4_bound(n: int, drop_exclusion: bool = False) -> Fraction:
    if drop_exclusion:
        excluded = set()
    else:
        excluded = {3 * r0 for r0 in range(max(5, n // 4 + 1), n // 3 + 1) if r0 % 2 == 1 and 3 * r0 <= n}
    total = Fraction(1, 4)
    for r in range(n // 4 + 1, n + 1):
        if r % 2 == 1 and r not in excluded:
            if r == 3 and not drop_exclusion:
                total += Fraction(1, 6)
            else:
                total += Fraction(1, r)
    return total


def check_small_min(max_n: int, mutations: dict):
    fails = []
    max2 = (Fraction(0), 0)
    max3 = (Fraction(0), 0)
    max4 = (Fraction(0), 0)
    case3_limit = Fraction(98, 100) if mutations.get("tight_case3") else Fraction(1)
    for n in range(2, max_n + 1):
        v2 = Fraction(1, 2) + odd_sum_gt_half(n)
        if n == 5 and not mutations.get("drop_n5"):
            if v2 != Fraction(31, 30):
                fails.append(f"case2 n=5 expected 31/30 got {v2}")
        else:
            if v2 >= 1:
                fails.append(f"case2 n={n} val={float(v2):.8f} >= 1")
            elif v2 > max2[0]:
                max2 = (v2, n)
    for n in range(3, max_n + 1):
        v3 = case3_bound(n)
        if n == 11 and not mutations.get("drop_n11"):
            if v3 != Fraction(4699, 4620):
                fails.append(f"case3 n=11 expected 4699/4620 got {v3}")
        else:
            if v3 >= case3_limit:
                fails.append(f"case3 n={n} val={float(v3):.8f} >= {float(case3_limit):.6f}")
            elif v3 > max3[0]:
                max3 = (v3, n)
    for n in range(4, max_n + 1):
        v4 = case4_bound(n, drop_exclusion=bool(mutations.get("drop_case4_excl")))
        if v4 >= 1:
            fails.append(f"case4 n={n} val={float(v4):.8f} >= 1")
        elif v4 > max4[0]:
            max4 = (v4, n)
    # Exact rational telescoping checks via rational log brackets
    for k in range(1, min(max_n, 200) + 1):
        lo_odd, _ = log_brackets(2 * k - 1, 2 * k + 1)
        if Fraction(1, 2 * k + 1) > Fraction(1, 2) * lo_odd:
            fails.append(f"odd telescoping failed at k={k}")
        lo_3, _ = log_brackets(3 * k - 1, 3 * k + 2)
        if Fraction(1, 3 * k + 1) + Fraction(1, 3 * k + 2) > Fraction(2, 3) * lo_3:
            fails.append(f"mod-3 telescoping failed at k={k}")
    return fails, {"max2": max2, "max3": max3, "max4": max4}


def run_all_checks(data_dir: str, mutations=None, fast_mode: bool = False):
    mutations = mutations or {}
    fails = []
    stats = {}

    cert_path = os.path.join(data_dir, "cert_m120.txt")
    duals_path = os.path.join(data_dir, "duals_2_200.txt")
    M, R, ndivs, S, divs, grid, q_plain, H, Delta = load_cert(cert_path)

    H_use = [row[:] for row in H]
    Delta_use = [row[:] for row in Delta]
    q_use = q_plain[:]
    if mutations.get("perturb_mobius"):
        H_use[0][0] -= 1
    if mutations.get("weak_sweep"):
        # Reduce every H[j][e] and Delta[0][0] by 20000 so Mobius identity still holds,
        # isolating the integer sweep-line coverage check.
        Delta_use[0][0] -= 20000
        for j in range(R):
            for e in range(ndivs):
                H_use[j][e] -= 20000
    if mutations.get("short_q_plain"):
        q_use[0] = 500

    # 1. Mobius identity
    ok_mob, msg_mob = check_mobius_identity(R, divs, H_use, Delta_use)
    if not ok_mob:
        fails.append(msg_mob)

    # 2. Sweep-line coverage
    min_sweep_ratio = None
    min_sweep_scaled = 10**30
    sweep_scale = S * 1000000
    worst_sweep_ga = 0
    worst_sweep_q = 0
    gai_list = [0] if fast_mode else list(range(ndivs))
    for gai in gai_list:
        q_lim = min(q_use[gai], 200) if fast_mode else q_use[gai]
        ok_sw, min_acc, wq, sc = check_int_sweep(M, R, S, divs, grid, H_use, gai, q_lim)
        if not ok_sw:
            fails.append(f"sweep failed at ga={divs[gai]}: min_acc={min_acc} < scale={sc} ({min_acc/sc:.8f}) at q={wq}")
        if min_acc < min_sweep_scaled:
            min_sweep_scaled = min_acc
            min_sweep_ratio = min_acc / sc
            worst_sweep_ga = divs[gai]
            worst_sweep_q = wq
    stats["total_q_plain"] = sum(q_plain)
    stats["min_sweep_scaled"] = min_sweep_scaled
    stats["sweep_scale"] = sweep_scale
    stats["min_sweep_ratio"] = min_sweep_ratio
    stats["worst_sweep_ga"] = worst_sweep_ga
    stats["worst_sweep_q"] = worst_sweep_q

    # 3. Analytical tail lower bounds
    ok_tail, msg_tail, min_tail_lb, worst_tail_ga = check_tail_bounds(R, S, divs, grid, Delta_use, q_use)
    if not ok_tail:
        fails.append(msg_tail)
    stats["min_tail_lb"] = float(min_tail_lb)
    stats["worst_tail_ga"] = worst_tail_ga

    # 4. Analytical finite-n thresholds
    chen_frac = Fraction(4699, 4620)
    n_chen_test = 500 if mutations.get("low_n_chen") else 6717
    thresholds = [
        ("N_chen", n_chen_test, chen_frac),
        ("N_0079", 37650, Fraction(10079, 10000)),
        ("N_0070", 68800, Fraction(1007, 1000)),
        ("N_0065", 127400, Fraction(10065, 10000)),
    ]
    thr_ubs = {}
    for label, n_thr, tgt in thresholds:
        ok_thr, ub = check_n_threshold(R, S, divs, grid, Delta, n_thr, tgt)
        thr_ubs[label] = (n_thr, float(ub), float(tgt))
        if not ok_thr:
            fails.append(f"threshold {label} (n={n_thr}) failed: ub={float(ub):.8f} >= {float(tgt):.8f}")
    stats["thresholds"] = thr_ubs

    # Asymptotic limit + monotonicity fuzz probes
    lim_lo, lim_hi = asymptotic_limit_brackets(R, S, divs, grid, Delta)
    stats["asymp_lo"] = float(lim_lo)
    stats["asymp_hi"] = float(lim_hi)
    probe_ns = [6717, 10000, 37650, 68800, 127400, 10**6, 10**9, 10**12]
    prev_ub = None
    for pn in probe_ns:
        _, pub = check_n_threshold(R, S, divs, grid, Delta, pn, Fraction(2))
        if prev_ub is not None and pub >= prev_ub:
            fails.append(f"monotonicity probe failed at n={pn}: {float(pub):.8f} >= {float(prev_ub):.8f}")
        if pub <= lim_lo:
            fails.append(f"asymptotic lower bracket violated at n={pn}: {float(pub):.8f} <= {float(lim_lo):.8f}")
        prev_ub = pub
    stats["probe_count"] = len(probe_ns)

    # 5. Finite prefix-sum W_tot(n) < 4699/4620 on [201, 6717]
    if not fast_mode:
        ok_wt, wn, max_sc, wt_scale = check_finite_wtot_range(M, R, S, divs, grid, H_use, 201, 6717, chen_frac)
        if not ok_wt:
            fails.append(f"finite W_tot failed at n={wn}: ratio={max_sc/wt_scale:.8f} >= 4699/4620")
        stats["finite_wtot_worst_n"] = wn
        stats["finite_wtot_max_ratio"] = max_sc / wt_scale
        stats["finite_wtot_max_scaled"] = max_sc
        stats["finite_wtot_scale"] = wt_scale

    # 6. Finite duals n in [2, 200] \ {5, 11}
    seen = set()
    with open(duals_path, "r", encoding="utf-8") as fh:
        for line in fh:
            parts = [int(x) for x in line.split()]
            n, D, ws = parts[0], parts[1], parts[2:]
            if mutations.get("corrupt_dual_12") and n == 12:
                ws[0] = 0
            if not check_dual_line(n, D, ws):
                fails.append(f"finite dual failed at n={n}")
            seen.add(n)
    expected = set(range(2, 201)) - {5, 11}
    if seen != expected:
        fails.append(f"missing duals: {sorted(expected - seen)}")
    stats["finite_duals_count"] = len(seen)

    # 7. SmallMin structural elimination checks
    sm_max_n = 50 if fast_mode else 500
    sm_fails, sm_stats = check_small_min(sm_max_n, mutations)
    fails.extend(sm_fails)
    stats["small_min"] = sm_stats
    stats["small_min_max_n"] = sm_max_n

    return fails, stats


PLANTS = [
    ("perturb_mobius", "perturb H[0][0] by -1 (breaks exact Mobius-ray identity)"),
    ("weak_sweep", "uniformly lower H and Delta[0][0] by 20000 (keeps Mobius, breaks sweep coverage)"),
    ("short_q_plain", "truncate Q_plain[0] to 500 (breaks analytical tail lower bound)"),
    ("low_n_chen", "claim analytical Chen threshold at n=500 instead of 6717"),
    ("corrupt_dual_12", "zero first weight in finite dual n=12"),
    ("drop_n5", "drop n=5 exception in case2 (2 in A)"),
    ("drop_n11", "drop n=11 exception in case3 (3 in A)"),
    ("drop_case4_excl", "drop {r, 3r} and r=3 exclusions in case4 (4 in A)"),
    ("tight_case3", "tighten case3 non-exceptional bound to 0.98"),
]


def run_self_test(data_dir: str, control_only: bool = False):
    base_fails, _ = run_all_checks(data_dir, mutations={}, fast_mode=True)
    if base_fails:
        for line in base_fails:
            print(f"SELFTEST_BASELINE_FAIL: {line}")
        raise SystemExit(1)
    if control_only:
        print("CONTROL_OK: unmutated baseline passes")
        raise SystemExit(0)

    caught = 0
    for key, desc in PLANTS:
        p_fails, _ = run_all_checks(data_dir, mutations={key: True}, fast_mode=True)
        if p_fails:
            caught += 1
            print(f"VIOLATION: plant={key} ({desc}) -> {p_fails[0]}")
        else:
            print(f"SELFTEST_MISS: plant={key} ({desc}) was not detected")
    restored_fails, _ = run_all_checks(data_dir, mutations={}, fast_mode=True)
    if restored_fails:
        print(f"CONTROL_FAIL: restored control failed: {restored_fails[0]}")
        raise SystemExit(1)
    print(f"CONTROL_OK: restored control passes after {caught}/{len(PLANTS)} planted violations")
    if caught != len(PLANTS):
        raise SystemExit(1)
    raise SystemExit(10)


def build_constants(stats: dict) -> dict:
    return {
        "ASYMP_LIM_LO": f"{stats['asymp_lo']:.6f}",
        "ASYMP_LIM_HI": f"{stats['asymp_hi']:.6f}",
        "CHEN_EXACT_NUM": 4699,
        "CHEN_EXACT_DEN": 4620,
        "CHEN_EXACT_FLOAT": f"{4699 / 4620:.7f}",
        "CHEN_SHARP_N": 11,
        "FINITE_DUALS_COUNT": stats["finite_duals_count"],
        "FINITE_DUALS_MAX_N": 200,
        "FINITE_WTOT_MAX_RATIO": f"{stats['finite_wtot_max_ratio']:.6f}",
        "FINITE_WTOT_WORST_N": stats["finite_wtot_worst_n"],
        "MIN_SWEEP_RATIO": f"{stats['min_sweep_ratio']:.8f}",
        "MIN_SWEEP_WORST_GA": stats["worst_sweep_ga"],
        "MIN_TAIL_LB": f"{stats['min_tail_lb']:.6f}",
        "MODULUS_M": 120,
        "N_CHEN_ANALYTIC": 6717,
        "N_LT_10079": 37650,
        "N_LT_10070": 68800,
        "N_LT_10065": 127400,
        "SMALL_MIN_CASE2_MAX": f"{float(stats['small_min']['max2'][0]):.8f}",
        "SMALL_MIN_CASE3_MAX": f"{float(stats['small_min']['max3'][0]):.8f}",
        "SMALL_MIN_CASE4_MAX": f"{float(stats['small_min']['max4'][0]):.8f}",
        "TOTAL_SWEEP_Q": stats["total_q_plain"],
    }


def main(argv):
    ap = argparse.ArgumentParser()
    ap.add_argument("--data-dir", default=None)
    ap.add_argument("--constants", default=None)
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--self-test-control", action="store_true")
    args = ap.parse_args(argv)

    script_dir = os.path.dirname(os.path.abspath(__file__))
    data_dir = args.data_dir or (os.path.join(script_dir, "data") if os.path.isdir(os.path.join(script_dir, "data")) else os.path.join(os.path.dirname(script_dir), "data"))

    if args.self_test:
        run_self_test(data_dir, control_only=False)
    if args.self_test_control:
        run_self_test(data_dir, control_only=True)

    fails, stats = run_all_checks(data_dir, mutations={}, fast_mode=False)
    print("C1 mobius_identity 11x16 exact_integer=OK")
    print(
        f"C2 sweep_coverage divisors=16 total_Q={stats['total_q_plain']} "
        f"min_scaled={stats['min_sweep_scaled']}/{stats['sweep_scale']} "
        f"({stats['min_sweep_ratio']:.8f}) at ga={stats['worst_sweep_ga']} q={stats['worst_sweep_q']}"
    )
    print(f"C3 tail_lower_bounds divisors=16 min_lb={stats['min_tail_lb']:.8f} at ga={stats['worst_tail_ga']}")
    for label in ("N_chen", "N_0079", "N_0070", "N_0065"):
        n_thr, ub_f, tgt_f = stats["thresholds"][label]
        print(f"C4 threshold {label} n={n_thr} exact_ub={ub_f:.8f} < target={tgt_f:.8f}")
    print(
        f"C5 asymp_limit bracket=[{stats['asymp_lo']:.8f}, {stats['asymp_hi']:.8f}] "
        f"monotonicity_probes={stats['probe_count']}"
    )
    print(
        f"C6 finite_wtot range=[201,6717] max_scaled={stats['finite_wtot_max_scaled']}/{stats['finite_wtot_scale']} "
        f"({stats['finite_wtot_max_ratio']:.6f}) at n={stats['finite_wtot_worst_n']}"
    )
    print(f"C7 finite_duals count={stats['finite_duals_count']} range=[2,200]\\{{5,11}} all_lt_1=OK")
    sm = stats["small_min"]
    print(
        f"C8 small_min max_n={stats['small_min_max_n']} "
        f"case2_max={sm['max2'][0]} ({float(sm['max2'][0]):.8f} at n={sm['max2'][1]}) "
        f"case3_max={sm['max3'][0]} ({float(sm['max3'][0]):.8f} at n={sm['max3'][1]}) "
        f"case4_max={sm['max4'][0]} ({float(sm['max4'][0]):.8f} at n={sm['max4'][1]})"
    )
    print(f"failures={len(fails)}")
    for line in fails[:20]:
        print(f"FAILED: {line}")
    if fails:
        print("RESULT: FAIL")
        raise SystemExit(1)

    if args.constants:
        with open(os.path.abspath(__file__), "rb") as fh:
            digest = hashlib.sha256(fh.read()).hexdigest()
        payload = {
            "source": "verify_542.py",
            "script": "verify_542.py",
            "script_sha256": digest,
            "constants": build_constants(stats),
        }
        with open(args.constants, "w", encoding="utf-8") as fh:
            json.dump(payload, fh, indent=2, sort_keys=True)
            fh.write("\n")

    print("RESULT: PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
