#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1
export GIT_OPTIONAL_LOCKS=0
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"

fail() {
  echo "FAIL: $*" >&2
  exit 1
}

diag() { grep -E '(^warning:|: warning:|^error:|: error:)' "$1" || true; }
nodiag() { grep -vE 'declaration uses .sorry.' || true; }

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

echo "== 1. statement and upstream definition identity (with planted negative controls)"
python3 -B scripts/check_statements.py
rc=0
python3 -B scripts/check_statements.py --self-test > "$tmp/cs_selftest.txt" 2>&1 || rc=$?
[ "$rc" -eq 10 ] || { cat "$tmp/cs_selftest.txt"; fail "check_statements.py --self-test exited $rc (expected 10)"; }
echo "PASS: scripts/check_statements.py and its 6 negative controls passed"

if [ ! -d ".lake/packages/mathlib/.lake/build" ]; then
  echo "== fetching the Mathlib build cache"
  lake exe cache get || echo "(cache fetch unavailable; building from source)"
fi

echo "== 2. Challenge.lean elaboration (must emit exactly the 15 expected sorry warnings and no others)"
rc=0
lake env lean Challenge.lean > "$tmp/challenge.log" 2>&1 || rc=$?
[ "$rc" -eq 0 ] || { cat "$tmp/challenge.log"; fail "Challenge.lean did not elaborate (exit $rc)"; }
sorry_warns="$(grep -cE 'declaration uses .sorry.' "$tmp/challenge.log" || true)"
[ "$sorry_warns" -eq 15 ] || { cat "$tmp/challenge.log"; fail "expected 15 sorry warnings in Challenge.lean, got $sorry_warns"; }
if diag "$tmp/challenge.log" | nodiag | grep -q .; then
  diag "$tmp/challenge.log" | nodiag
  fail "unexpected extra diagnostics in Challenge.lean"
fi
echo "PASS: Challenge.lean elaborated cleanly with exactly 15 deliberate sorry holes and 0 other warnings"

echo "== 3. lake build Erdos542 Solution (0 errors, 0 warnings)"
rc=0
lake build Erdos542 Solution > "$tmp/build.log" 2>&1 || rc=$?
cat "$tmp/build.log"
[ "$rc" -eq 0 ] || fail "lake build exited $rc"
if diag "$tmp/build.log" | grep -q .; then
  fail "lake build produced warnings or errors"
fi
echo "PASS: lake build Erdos542 Solution succeeded with 0 errors and 0 warnings"

echo "== 4. Lean gate (source scan, leanchecker kernel replay, out-of-band axiom audit)"
python3 -B scripts/lean_gate.py --root . --module Erdos542 --module Solution \
  --theorem Erdos542Proof.upstream_isLcmFree \
  --theorem Erdos542Proof.upstream_uncovered \
  --theorem Erdos542Proof.only_two_of_min_le_four \
  --theorem Erdos542Proof.only_two_of_min_le_six \
  --theorem Erdos542Proof.sum_lt_one_of_mem_le_six \
  --theorem Erdos542Proof.only_two_of_le_200 \
  --theorem Erdos542Proof.classification_ge_chen \
  --theorem Erdos542Proof.chen_for_all_gt_eleven \
  --theorem Erdos542Proof.erdos_542.variants.chen \
  --theorem Erdos542Proof.erdos_542.variants.sharp \
  --theorem Erdos542Proof.frontier_lt_10079 \
  --theorem Erdos542Proof.frontier_lt_10070 \
  --theorem Erdos542Proof.frontier_lt_10065 \
  --theorem Erdos542Proof.isLcmFree_eleven \
  --theorem Erdos542Proof.sum_eleven_eq_rat \
  --theorem Erdos542Proof.not_isLcmFree_six_two_three_five \
  --theorem Erdos542Proof.isLcmFree_nineteen_min_five \
  --theorem Erdos542Proof.isLcmFree_five \
  --theorem Erdos542Proof.sum_five \
  --theorem Erdos542Proof.sum_five_gt_one \
  --theorem Erdos542Proof.sum_eleven \
  --theorem Erdos542Proof.sum_eleven_gt_one \
  --theorem Erdos542Proof.isLcmFree_one \
  --theorem Erdos542Proof.sum_one \
  --theorem Erdos542Proof.only_two_of_min_le_four_thm \
  --theorem Erdos542Proof.only_two_of_min_le_six_thm \
  --theorem Erdos542Proof.sum_lt_one_of_mem_le_six_thm \
  --theorem Erdos542Proof.only_two_of_le_200_thm \
  --theorem Erdos542Proof.classification_ge_chen_thm \
  --theorem Erdos542Proof.chen_for_all_gt_eleven_thm \
  --theorem Erdos542Proof.erdos_542.variants.chen_thm \
  --theorem Erdos542Proof.erdos_542.variants.sharp_thm \
  --theorem Erdos542Proof.frontier_lt_10079_thm \
  --theorem Erdos542Proof.frontier_lt_10070_thm \
  --theorem Erdos542Proof.frontier_lt_10065_thm \
  --theorem Erdos542Proof.isLcmFree_eleven_thm \
  --theorem Erdos542Proof.sum_eleven_eq_rat_thm \
  --theorem Erdos542Proof.not_isLcmFree_six_two_three_five_thm \
  --theorem Erdos542Proof.isLcmFree_nineteen_min_five_thm \
  --theorem Erdos542Proof.isLcmFree_thousand_one_six \
  --theorem Erdos542Proof.six_mem_thousand_one_six \
  --theorem Erdos542Proof.sum_thousand_one_six_eq_rat \
  --theorem Erdos542Proof.sum_thousand_one_six_lt_one \
  --theorem Erdos542Proof.isLcmFree_twenty_three_min_seven
echo "PASS: Lean gate accepted all 44 audited declarations (2 upstream rfl bridges, 15 compared public theorems, 15 backing _thm theorems, 12 witness theorems)"

echo "== 5. Exact-arithmetic independent verifier (tools/verify_542.py) and planted self-tests"
python3 -B tools/verify_542.py --data-dir data
python3 -B tools/verify_542.py --data-dir data --self-test-control
rc=0
python3 -B tools/verify_542.py --data-dir data --self-test > "$tmp/v542_selftest.txt" 2>&1 || rc=$?
[ "$rc" -eq 10 ] || { cat "$tmp/v542_selftest.txt"; fail "verify_542.py --self-test exited $rc (expected 10)"; }
[ "$(grep -c '^VIOLATION:' "$tmp/v542_selftest.txt")" -eq 9 ] || fail "verify_542.py --self-test did not report 9 planted violations"
echo "PASS: verify_542.py passed baseline and caught 9/9 planted violations"

echo "== 5b. Exact-arithmetic verifier for the window packing certificate (tools/verify_window_packing.py) and planted self-tests"
python3 -B tools/verify_window_packing.py --constants "$tmp/constants_window.json"
python3 -B tools/verify_window_packing.py --self-test-control
rc=0
python3 -B tools/verify_window_packing.py --self-test > "$tmp/vwp_selftest.txt" 2>&1 || rc=$?
[ "$rc" -eq 10 ] || { cat "$tmp/vwp_selftest.txt"; fail "verify_window_packing.py --self-test exited $rc (expected 10)"; }
[ "$(grep -c '^VIOLATION:' "$tmp/vwp_selftest.txt")" -eq 10 ] || fail "verify_window_packing.py --self-test did not report 10 planted violations"
echo "PASS: verify_window_packing.py passed and caught 10/10 planted violations"

echo "== 6. SHA256SUMS completeness and digest verification"
python3 -I -B - <<'PY'
import hashlib, os, sys
listed = {}
with open("SHA256SUMS", encoding="utf-8") as fh:
    for line in fh:
        line = line.strip()
        if not line:
            continue
        h, rel = line.split(None, 1)
        listed[rel.strip()] = h
on_disk = []
for dp, dns, fns in os.walk("."):
    dns[:] = [d for d in dns if d not in (".git", ".lake", "__pycache__")]
    for fn in fns:
        rel = os.path.relpath(os.path.join(dp, fn), ".")
        if rel != "SHA256SUMS" and fn != ".DS_Store":
            on_disk.append(rel)
missing = sorted(set(on_disk) - set(listed))
extra = sorted(set(listed) - set(on_disk))
bad = [rel for rel, h in listed.items() if os.path.isfile(rel) and hashlib.sha256(open(rel, "rb").read()).hexdigest() != h]
if missing or extra or bad:
    sys.exit("FAIL: SHA256SUMS: missing %s, extra %s, wrong digest %s" % (missing, extra, bad))
print("PASS: every digest in SHA256SUMS matches and it lists all %d files of the repository" % len(on_disk))
PY

echo "RESULT: PASS"
