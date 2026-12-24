#!/usr/bin/env python3
"""Verify statement and definition identity across Challenge.lean, Solution.lean,
Erdos542/Defs.lean, Erdos542/Main.lean, Erdos542/Witnesses.lean, Erdos542/Upstream.lean,
comparator.json, and the vendored upstream FormalConjectures/ErdosProblems/542.lean.txt.
"""
from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
UPSTREAM_PATH = ROOT / "upstream" / "FormalConjectures-ErdosProblems-542.lean.txt"
UPSTREAM_SHA256 = "91a7566c2f25d64a87fd7b277f421f5775d1f63c3ab80fab7cb2cea8dbebf4f4"
UPSTREAM_BYTES = 6214


def norm_ws(s: str) -> str:
    return " ".join(s.split())


def extract_def(text: str, name: str) -> str:
    pat = re.compile(rf"(?ms)^def {re.escape(name)}\b.*?(?=\n\n|\nend\b|\Z)")
    m = pat.search(text)
    if not m:
        raise ValueError(f"Definition {name!r} not found")
    return norm_ws(m.group(0))


def extract_theorem_sig(text: str, name: str) -> str:
    pat = re.compile(rf"(?ms)^theorem {re.escape(name)}\b(.*?):=")
    m = pat.search(text)
    if not m:
        raise ValueError(f"Theorem {name!r} not found")
    return norm_ws(m.group(1))


def check_all(overrides: dict[str, str] | None = None) -> list[str]:
    ov = overrides or {}
    def read(rel: str) -> str:
        return ov[rel] if rel in ov else (ROOT / rel).read_text(encoding="utf-8")

    errors: list[str] = []

    # 1. Upstream vendored file digest & length
    up_bytes = ov["upstream_bytes"].encode("utf-8") if "upstream_bytes" in ov else UPSTREAM_PATH.read_bytes()
    actual_sha = hashlib.sha256(up_bytes).hexdigest()
    if actual_sha != UPSTREAM_SHA256 or len(up_bytes) != UPSTREAM_BYTES:
        errors.append(f"upstream digest/size mismatch: sha={actual_sha} len={len(up_bytes)}")

    up_text = read("upstream/FormalConjectures-ErdosProblems-542.lean.txt")
    defs_text = read("Erdos542/Defs.lean")
    up_lean = read("Erdos542/Upstream.lean")
    chal_text = read("Challenge.lean")
    sol_text = read("Solution.lean")
    main_text = read("Erdos542/Main.lean")
    wit_text = read("Erdos542/Witnesses.lean")
    win_text = read("Erdos542/WindowPacking.lean")
    comp = json.loads(read("comparator.json"))

    # 2. Verbatim definition identity across upstream, Defs.lean, Upstream.lean, Challenge.lean
    try:
        up_lcm = extract_def(up_text, "IsLcmFree")
        defs_lcm = extract_def(defs_text, "IsLcmFree")
        bridge_lcm = extract_def(up_lean, "IsLcmFree")
        chal_lcm = extract_def(chal_text, "IsLcmFree")
        if not (up_lcm == defs_lcm == bridge_lcm == chal_lcm):
            errors.append("IsLcmFree definition mismatch across upstream/Defs/Upstream/Challenge")
    except ValueError as e:
        errors.append(str(e))

    try:
        up_unc = extract_def(up_text, "uncovered")
        defs_unc = extract_def(defs_text, "uncovered")
        bridge_unc = extract_def(up_lean, "uncovered")
        if not (up_unc == defs_unc == bridge_unc):
            errors.append("uncovered definition mismatch across upstream/Defs/Upstream")
    except ValueError as e:
        errors.append(str(e))

    # 3. Upstream theorem signature identity (variants.chen and variants.sharp)
    for up_thm in ("erdos_542.variants.chen", "erdos_542.variants.sharp"):
        try:
            s_up = extract_theorem_sig(up_text, up_thm)
            s_ch = extract_theorem_sig(chal_text, up_thm)
            s_so = extract_theorem_sig(sol_text, up_thm)
            if not (s_up == s_ch == s_so):
                errors.append(f"Upstream signature mismatch for {up_thm}")
        except ValueError as e:
            errors.append(str(e))

    # 4. Every theorem in comparator.json matches verbatim across Challenge.lean, Solution.lean, and *_thm backing
    backing_sources = main_text + "\n\n" + wit_text + "\n\n" + win_text
    names = comp.get("theorem_names", [])
    if len(names) != 15:
        errors.append(f"Expected 15 compared theorems in comparator.json, got {len(names)}")
    for full_name in names:
        if not full_name.startswith("Erdos542Proof."):
            errors.append(f"Unexpected namespace in comparator.json: {full_name}")
            continue
        short = full_name[len("Erdos542Proof."):]
        try:
            s_ch = extract_theorem_sig(chal_text, short)
            s_so = extract_theorem_sig(sol_text, short)
            s_bk = extract_theorem_sig(backing_sources, short + "_thm")
            if s_ch != s_so:
                errors.append(f"Challenge vs Solution signature mismatch for {short}")
            if s_ch != s_bk:
                errors.append(f"Challenge vs backing _thm signature mismatch for {short}")
        except ValueError as e:
            errors.append(str(e))

    # 5. Challenge.lean imports Mathlib only (high trust) and has exactly 15 `sorry`
    chal_imports = [ln.strip() for ln in chal_text.splitlines() if "import " in ln and not ln.strip().startswith("--")]
    if chal_imports != ["public import Mathlib"]:
        errors.append(f"Challenge.lean unexpected imports: {chal_imports}")
    chal_code = re.sub(r"/-.*?-/", "", chal_text, flags=re.S)
    chal_code = re.sub(r"--[^\n]*", "", chal_code)
    sorry_count = len(re.findall(r"\bsorry\b", chal_code))
    if sorry_count != 15:
        errors.append(f"Expected exactly 15 sorry tokens in Challenge.lean code, found {sorry_count}")

    return errors


def self_test() -> int:
    base_errs = check_all()
    if base_errs:
        print("CONTROL_FAIL:", base_errs)
        return 1
    plants = [
        ("corrupt_upstream_digest", {"upstream_bytes": "corrupted"}),
        ("corrupt_chal_def", {"Challenge.lean": (ROOT / "Challenge.lean").read_text().replace("n < Nat.lcm a b", "n ≤ Nat.lcm a b")}),
        ("corrupt_chal_chen_thr", {"Challenge.lean": (ROOT / "Challenge.lean").read_text().replace("172509 < n", "172510 < n")}),
        ("corrupt_sol_10065", {"Solution.lean": (ROOT / "Solution.lean").read_text().replace("127400 ≤ n", "127401 ≤ n")}),
        ("corrupt_chal_import", {"Challenge.lean": (ROOT / "Challenge.lean").read_text().replace("public import Mathlib", "public import Erdos542")}),
        ("corrupt_comparator_count", {"comparator.json": json.dumps({"theorem_names": []})}),
    ]
    caught = 0
    for name, ov in plants:
        errs = check_all(ov)
        if errs:
            caught += 1
            print(f"VIOLATION: {name} -> {errs[0]}")
        else:
            print(f"MISSED: {name}")
            return 1
    if caught != len(plants):
        return 1
    print(f"CONTROL_OK: {caught}/{len(plants)} planted violations caught")
    return 10


def main() -> int:
    if "--self-test" in sys.argv:
        return self_test()
    errs = check_all()
    if errs:
        for e in errs:
            print("ERROR:", e)
        return 1
    print("PASS: upstream SHA-256, 2 definitions, 2 upstream statements, and all 15 Challenge/Solution/_thm signatures match verbatim")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
