# Erdős Problem #542 (LCM-Free Sets and Reciprocal Sums): Sharp `n > 11` Chen Threshold, Partial Only-Two Classification (`min A ≤ 6`, `n ≤ 200`), and Explicit Pure-Kernel Bounds Below `1.0065`

> **Status (`v0.2.0`, 24 December 2026; adds the window packing module `Erdos542/WindowPacking.lean`, which extends the small-minimum classification from `min A ≤ 4` to `min A ≤ 6`):** Unconditional **pure-kernel Lean 4** formalization (Lean and Mathlib `v4.37.0`, module system; zero `sorry` outside `Challenge.lean`, zero `admit`, zero `native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only; all 15 compared theorems kernel-replayed by `leanchecker`, `con-ron`, and `nanoda`). The `v4.34.1` proof snapshot behind the first 13 compared theorems passed an independent cross-family proof-blind statement check (`MATCH / NON-VACUOUS`) and blind adversarial review (`NO OBJECTION FOUND`); the shipped `v4.37.0` module-system port of that snapshot adds only the documented mechanical port edits listed under **Port from the Reviewed `v4.34.1` Snapshot to `v4.37.0`**. The window packing module added in `v0.2.0` postdates those reviews: it is verified mechanically, was examined by two further cross-family reviews (see **Evidence Labels**), and is independent of the partial Lean proofs of other repositories listed under **Prior Work**. **The full conjecture `erdos_542.variants.only_two` (for all `n`) and `erdos_542.variants.one_add_little_o` are NOT proved here.**

---

## Problem Statement

For $n \in \mathbb{N}$, call a set $A \subseteq \{1, \dots, n\}$ **LCM-free** (`IsLcmFree n A`) if $\operatorname{lcm}(a, b) > n$ for all distinct $a, b \in A$:

```lean
def IsLcmFree (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 n ∧ (A : Set ℕ).Pairwise fun a b ↦ n < Nat.lcm a b
```

This definition reproduces `Erdos542.IsLcmFree` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/2b2948b71928c7ed08fd6f32622d83f8379fc77b/FormalConjectures/ErdosProblems/542.lean) (`FormalConjectures/ErdosProblems/542.lean`, pinned commit `2b2948b71928c7ed08fd6f32622d83f8379fc77b`, SHA-256 `91a7566c2f25d64a87fd7b277f421f5775d1f63c3ab80fab7cb2cea8dbebf4f4`, 6,214 bytes) word for word; `Erdos542/Upstream.lean` proves by `rfl` that `Erdos542Proof.IsLcmFree` and `Erdos542Proof.uncovered` coincide definitionally with those upstream definitions.

- **Schinzel & Szekeres (1959)** proved $\sum_{a \in A} 1/a \le 31/30$ for all $n$ (sharp at $A = \{2, 3, 5\}$, $n = 5$).
- **Chen (1996)** proved that for all $n > 172,509$,
  $$\sum_{a \in A} \frac{1}{a} < \frac{1}{3} + \frac{1}{4} + \frac{1}{5} + \frac{1}{7} + \frac{1}{11} = \frac{4699}{4620} \approx 1.0170996,$$
  and $\limsup_{n \to \infty} \max_A \sum_{a \in A} 1/a \le 1.0170166$.
- **Erdős, Schinzel, and Szekeres** conjectured (`erdos_542.variants.only_two`) that $\{2, 3, 5\}$ and $\{3, 4, 5, 7, 11\}$ are the only two LCM-free sets with $\sum_{a \in A} 1/a > 1$.

---

## What Is Proved Here (15 Compared Theorems in `Challenge.lean` / `Solution.lean`)

All 15 public theorems in `Solution.lean` are proved unconditionally in pure-kernel Lean 4 (`propext`, `Classical.choice`, `Quot.sound` only):

1. **Sharp `n > 11` Chen Threshold, Global Classification `≥ 4699/4620`, and Upstream Statements**
   - `Erdos542Proof.erdos_542.variants.chen`: exact upstream Chen theorem (`172509 < n → ∑ a ∈ A, 1/a < 1/3 + 1/4 + 1/5 + 1/7 + 1/11`).
   - `Erdos542Proof.chen_for_all_gt_eleven`: sharpens Chen's threshold from `172,509` all the way down to the optimal `11 < n`.
   - `Erdos542Proof.classification_ge_chen`: unconditional global classification for **all** `n : ℕ` — if `IsLcmFree n A` and `1/3 + 1/4 + 1/5 + 1/7 + 1/11 ≤ ∑ a ∈ A, 1/a`, then `(n = 5 ∧ A = {2, 3, 5}) ∨ (n = 11 ∧ A = {3, 4, 5, 7, 11})`.
   - `Erdos542Proof.erdos_542.variants.sharp`: exact upstream sharpness statement (`IsLcmFree 5 {2, 3, 5} ∧ ∑ a ∈ {2, 3, 5}, 1/a = 31/30`).

2. **Partial Unconditional Classification Toward `erdos_542.variants.only_two`**
   - `Erdos542Proof.only_two_of_min_le_four` (`Erdos542/SmallMin.lean`): for **all** `n : ℕ`, if `IsLcmFree n A`, `∃ a ∈ A, a ≤ 4`, and `1 < ∑ a ∈ A, 1/a`, then `A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11}`. Every non-exceptional case is eliminated uniformly via elementary harmonic-log telescoping (`Real.log_le_sub_one_of_pos`, `Real.exp_one_gt_d9`) and integer-rounded kernel `decide` on small `n`.
   - `Erdos542Proof.only_two_of_le_200` (`Erdos542/FiniteDuals.lean`): for **all** `n ≤ 200`, if `IsLcmFree n A` and `1 < ∑ a ∈ A, 1/a`, then `(n = 5 ∧ A = {2, 3, 5}) ∨ (n = 11 ∧ A = {3, 4, 5, 7, 11})`, certified by 197 exact integer top-half packing duals on `[2, 200] \ {5, 11}` checked with `O(log n)`-depth binary-split pure-kernel `decide`.
   - `Erdos542Proof.only_two_of_min_le_six` (`Erdos542/WindowPacking.lean`, `Erdos542/Main.lean`): for **all** `n : ℕ`, if `IsLcmFree n A`, `∃ a ∈ A, a ≤ 6`, and `1 < ∑ a ∈ A, 1/a`, then `A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11}`. If `q ∈ A` with `q ≤ 6`, every other `a ∈ A` satisfies `⌊n/a⌋ ≤ 5` and `q ∤ k·a` for `k ≤ ⌊n/a⌋`; the window weight `α_{⌊n/m⌋} / m` on `(n/6, n]` (zero on multiples of `q`) with `α = (1, 1/2, 1/6, 1/6, 0)` then covers every constraint, with total mass split into four harmonic layers, bounded for `q ∈ {5, 6}` by pure-kernel `decide` on `201 ≤ n ≤ 1000` (80 blocks of ten values, integer-rounded certificate with denominator `10^6`) and by elementary logarithm telescoping for `n ≥ 1001`; the cases `q ≤ 4` are handled by the structural small-minimum lemmas of `Erdos542/SmallMin.lean`, and `n ≤ 200` by `only_two_of_le_200`. It subsumes `only_two_of_min_le_four`.
   - `Erdos542Proof.sum_lt_one_of_mem_le_six` (`Erdos542/WindowPacking.lean`): for **all** `n ≥ 1001`, if `IsLcmFree n A` and `q ∈ A` with `2 ≤ q ≤ 6`, then `∑ a ∈ A, 1/a < 1` (uniform quantitative form; the hypothesis `2 ≤ q` is necessary because `A = {1}` has sum `1`; final Lean constants `≈ 0.99722` for `q = 2` down to `≈ 0.99201` for `q = 6`).

3. **Explicit Pure-Kernel Asymptotic Upper Bounds Below `1.0079`, `1.0070`, and `1.0065`**
   Built from a modulus-`M = 120`, `R = 11` harmonic-bucket modular weight function `w120` (`Erdos542/ModularCore.lean`, `ModularData1.lean`–`ModularData3.lean`, `ModularWeight.lean`) with exact integer Möbius-ray decomposition, pure-kernel 420-slot sweep-line coverage over all 16 divisors of 120 (total sweep range `Q = 18,535`, minimum scaled sweep ratio `1.00015233`), analytical rational-log tail coverage (minimum tail lower bound `1.00010019`), pure-kernel finite prefix-sum upper bound `< 4699/4620` on `[201, 6717]` (peak `1.016366` at `n = 323`), and asymptotic dual mass `≈ 1.00591244`:
   - `Erdos542Proof.frontier_lt_10079`: `37650 ≤ n → ∑ a ∈ A, 1/a < 10079 / 10000`.
   - `Erdos542Proof.frontier_lt_10070`: `68800 ≤ n → ∑ a ∈ A, 1/a < 1007 / 1000`.
   - `Erdos542Proof.frontier_lt_10065`: `127400 ≤ n → ∑ a ∈ A, 1/a < 10065 / 10000`.

4. **Positive and Negative Non-Vacuity Witnesses (`Erdos542/Witnesses.lean`)**
   - `isLcmFree_eleven`, `sum_eleven_eq_rat` (`{3, 4, 5, 7, 11}` at `n = 11`, sum `4699/4620`).
   - `not_isLcmFree_six_two_three_five` (`¬ IsLcmFree 6 {2, 3, 5}`).
   - `isLcmFree_nineteen_min_five` (non-vacuity witness with `min A = 5` at `n = 19`).
   - `isLcmFree_thousand_one_six`, `six_mem_thousand_one_six`, `sum_thousand_one_six_eq_rat`, `sum_thousand_one_six_lt_one` (`{6, 1001}` at `n = 1001`, sum `1007/6006 < 1`: a concrete instance of `sum_lt_one_of_mem_le_six` with `q = 6`, so its hypotheses `1001 ≤ n`, `q ∈ A`, and `2 ≤ q ≤ 6` are jointly satisfiable; also a set with `min A = 6`).
   - `isLcmFree_twenty_three_min_seven` (`{7, 8, 9, 10, 11, 13, 17, 19, 23}` at `n = 23`: non-vacuity witness for the remaining open regime `min A ≥ 7`).

---

## What Is NOT Claimed Here

- **Full `Erdos542.erdos_542.variants.only_two` is NOT proved here.** The remaining case `n > 200` with `min A ≥ 7` and `1 < ∑ a ∈ A, 1/a < 4699/4620` (and `< 1.0065` for `n ≥ 127,400`) remains open in this formalization. Layer-constant window weights provably cannot go past `min A ≤ 6`: the exact optimum of the window layer LP for `Q = 6` is `log 360/6 + (2/15) log(7/6) ≈ 1.00157 > 1`, so the best layer bound for `q = 7` is `≈ 1.00135` (exact dual certificate in `tools/verify_window_packing.py`). See [`CONTINUE_PROMPT.md`](CONTINUE_PROMPT.md) for a ready-to-use continuation brief.
- **`Erdos542.erdos_542.variants.one_add_little_o` is NOT proved here** (our fixed-`M = 120` dual has asymptotic mass `≈ 1.00591244`; the `1 + o(1)` bound is already formalized in `shubhamphal/erdos-542`).
- **`parts.ii`, `variants.schinzel_szekeres`, and `variants.log_power` are NOT proved here** (Schinzel–Szekeres parts are already formalized in `plby/lean-proofs`).
- **This is NOT claimed as the tightest non-formal asymptotic constant.** Ayumu (`clawRxiv 2611.02950`, 2026-11-30) reports a tighter non-formal modular-weight asymptotic bound (`limsup ≤ 1.0037738`), and secondary pointers cited in Ayumu v6 / `lefttosolve` report smaller non-formal bounds (see **Prior Work** below). Our contribution is an **unconditional pure-kernel Lean 4 formalization** with zero `native_decide`.

---

## Evidence Labels

- **Formalization:** Kernel-verified Lean 4 (`v4.37.0`, module system), `leanchecker` replayed, Comparator checked (`Challenge.lean` / `Solution.lean`, all 15 compared theorems), and independently replayed by two second kernels: `con-ron` in verified mode (the export of `Solution`, and a challenge comparison against `Challenge`) and `nanoda` (with `propext`, `Quot.sound`, and `Classical.choice` as the only permitted axioms, enforced as a hard error); standard axioms only.
- **Statement fidelity:** `Erdos542Proof.IsLcmFree` and `Erdos542Proof.uncovered` match pinned `FormalConjectures/ErdosProblems/542.lean` word for word (`scripts/check_statements.py` + `rfl` in `Erdos542/Upstream.lean`); `erdos_542.variants.chen` and `erdos_542.variants.sharp` match the upstream signatures verbatim.
- **Review status:** A cross-family proof-blind statement check (`MATCH / NON-VACUOUS`) and a blind adversarial review (`NO OBJECTION FOUND`) were completed on the frozen `v4.34.1` snapshot behind the first 13 compared theorems. On the `v0.2.0` candidate, two further cross-family reviews were run: a proof-blind statement check found all 15 compared Lean statements `MATCH / NON-VACUOUS`, and a blind adversarial review (with its own from-scratch build, `leanchecker` replay, Comparator, `con-ron`, and `nanoda` replays) found no mathematical, Lean, Gate-0, Comparator, or second-kernel defect. Both returned their verdicts with requests for local corrections confined to documentation, metadata, docstrings, non-vacuity witnesses, and packet hygiene (including the second-kernel and port wording of the candidate); those corrections are applied in this release, and the verdicts pertain to the candidate that preceded them. No human mathematician has refereed the proofs.

---

## Prior Work (Checked 2026-12-24T05:50Z)

Full dated record in [`docs/prior_work_2026-12-23.md`](docs/prior_work_2026-12-23.md). All external claims are cited neutrally without judging correctness:

- **Schinzel & Szekeres (1959)** (*Acta Sci. Math. Szeged* 20, 221–229): proved $\sum 1/a \le 31/30$ and sharpness at $\{2, 3, 5\}$.
- **Chen (1996)** (*Acta Sci. Math. Szeged* 62, 101–114): proved $\sum 1/a < 4699/4620$ for $n > 172,509$ and $\limsup \le 1.0170166$. Our formalization proves Chen's exact upstream statement independently in pure-kernel Lean 4 and sharpens the threshold to the optimal $n > 11$.
- **`plby/lean-proofs`** (`8822f7dd`, registered in `formal-conjectures`): formalizes Schinzel–Szekeres (`parts.i`, `parts.ii`, `variants.sharp`, `variants.schinzel_szekeres`).
- **Ayumu (`clawRxiv 2611.02950`, 2026-11-30; mirror `tomo3141592653/ayumurxiv`)**: introduces $\gcd(m, N)$-modular residue-class weights and reports non-formally $\limsup \le 1.0037738$ (below our `1.005912` asymptotic limit) plus a computer-assisted `only_two` result under $\min A > n/40$ and the window bound $\sum 1/a \le 0.998406 + o(1)$ for $a > n/K$, $K \le 300$. Its v6 files include a Lean window certificate with weights indexed by $\lfloor 2n/m \rfloor$ and $m \bmod 6$ ($K \le 300$: $\sum 1/a \le 1 + \eta$ eventually in $n$), the same layered, residue-dependent weight family as the modular window certificates discussed in [`CONTINUE_PROMPT.md`](CONTINUE_PROMPT.md) (read on 2026-12-24, not rebuilt here).
- **`shubhamphal/erdos-542`** (2026-12-01, open PR `google-deepmind/formal-conjectures#8986`): Lean 4 formalization of `erdos_542.variants.one_add_little_o` ($\sum 1/a \le 1 + o(1)$) with effective bounds $1 + \frac{3/2}{(\log\log n)^{13/10}}$ ($n \ge 16$) and $1 + \frac{1/100}{(\log\log n)^{13/10}}$ ($n \ge \lceil \exp(1.015 \times 10^9) \rceil$), using `native_decide` in Layer 2. Our unconditional pure-kernel `< 1.0065` for $n \ge 127,400$ improves on its universal $n \ge 16$ effective rate up to $n \approx \exp(\exp(65.74))$ (and beats the $\exp(1.015 \times 10^9)$ activation threshold of its second regime).
- **Sai Smaran S B (`hexagonmath.org`)**: Lean 4 verified 2-adic LP dual giving $< 1.016$ for $n \ge 2,000$ (effective formula $1.007883 + 15/n + 320/n^2$, algebraic crossover below $4699/4620$ at $n = 1,649$), $< 1.008$ for $n \ge 150,000$, and $\limsup \le 1.007883$. Our bounds are **complementary on intermediate `n` and tighter at large `n`**: on $2,000 \le n < 37,650$ (and algebraically from $n = 1,649$), Sai Smaran S B's Lean bound $< 1.016$ is tighter than our certified $4699/4620 \approx 1.0170996$, whereas our formalization covers the unique Lean-vs-Lean range $11 < n < 2,000$ (sharp Chen $n > 11$, global classification $\ge 4699/4620$, `only_two` for $n \le 200$ and $\min A \le 6$), strictly beats their effective formula $1.007883 + 15/n + 320/n^2$ on $37,650 \le n < 68,800$ via `< 1.0079`, and strictly beats their asymptotic constant $1.007883$ itself for all $n \ge 68,800$ (`< 1.0070` at $n \ge 68,800$, `< 1.0065` at $n \ge 127,400$).
- **`arhancanli/quantavane-lean-records`** (`erdos-542/Erdos542Bitmask.lean`, 2026-12-12): Lean 4 proof of `only_two_le_12` ($n \le 12$, standard axioms only). Our `only_two_of_le_200` independently proves $n \le 12$ and extends complete pure-kernel verification to all $n \le 200$.
- **Huan He & Yinghui Yang** (Zenodo `10.5281/zenodo.25392123`, 2026-12-18): unrefereed preprint proposing a computer-assisted proof of `only_two` via LaTeX, Python checkers, and conditional Dafny proofs (not end-to-end machine verified; no Lean 4 proof). Cited neutrally without judgment of correctness.
- **`lefttosolve2/open-math-agents`**: Lean 4 reduction tree for `only_two` (`R1`–`R3`: `R3` reduces to four hypotheses `H1`–`H4` plus $n \le 11$; `R1` handles $2 \in A$) whose leaves partly carry Lean proof files (source read at commit `a055a4873ceb4de5c2202e4ccb7b99eb5beeb6ce` on 2026-12-24, not rebuilt here): `5 ∈ A → ∑ 1/a ≤ 1` for `12 ≤ n`; `7 ∈ A → ∑ 1/a ≤ 1` and `∃ a ∈ A, 8 ≤ a ≤ 28 → ∑ 1/a ≤ 1` for `250000 < n`; and the window case `∀ a ∈ A, n < 7a → ∑ 1/a ≤ 1` for `250000 < n`. No proof of the full statement was present (the leaves `R3.H1`, `12 ≤ n ≤ 250000`, and `R3.H4` were open). `only_two_of_min_le_six` and `sum_lt_one_of_mem_le_six` are independent of that tree. The same repository holds a Lean 4 proof of the exact upstream `erdos_542.variants.chen` statement (`proofs/Erdos542.erdos_542.variants.chen.lean`).
- **Secondary pointers cited in Ayumu v6 / `lefttosolve` (recorded neutrally):** Haoyu Chen (Oct 2026, non-formal bound $1.00189053 + 4162.91/n$), `samyycX` (non-formal $\limsup < 1.000319$), and Ayumu's $\gcd(m, 6)$ Lean window certificate.

---

## Port from the Reviewed `v4.34.1` Snapshot to `v4.37.0`

For the 13 compared theorems of the `v0.1.0` release and their proof modules, the shipped `v4.37.0` repository differs from the blind-reviewed `v4.34.1` packet by exactly these mechanical edits (zero mathematical changes, zero statement weakenings). The `v0.2.0` additions are listed separately below:

1. Lean `module` headers, `public import` lines, `@[expose] public section ... end` wrappers, and removal of `private` modifiers on helper declarations used by public theorems across `Erdos542/*.lean`.
2. Backing `*_thm` renames for the 13 compared theorems in `Erdos542/Main.lean` and `Erdos542/Witnesses.lean` (plus `erdos_542.variants.sharp_thm := ⟨isLcmFree_five, sum_five⟩`), paired with `Challenge.lean`, `Solution.lean`, `Erdos542/Upstream.lean`, `Erdos542.lean`, and `comparator.json`.
3. Two Mathlib `v4.37.0` deprecated-name updates in `Erdos542/SmallMin.lean` to maintain zero warnings: four calls to `Finset.nonempty_iff_ne_empty.mpr` replaced by `Finset.ne_empty_iff_nonempty.mp`, and one call to `Real.exp_nat_mul` replaced by `Real.exp_natCast_mul`.
4. One fallback path adjustment in `tools/verify_542.py` so its default `--data-dir` resolves both `data/` beside the script and `../data` from `tools/`.

---

## Additions in `v0.2.0` (Not Part of the Reviewed `v4.34.1` Snapshot)

1. `Erdos542/WindowPacking.lean`: pure-kernel proofs of `only_two_of_min_le_six` and `sum_lt_one_of_mem_le_six`, both added to `Challenge.lean`, `Solution.lean`, and `comparator.json` (15 compared theorems); see **Prior Work** for related partial Lean results in other repositories.
2. `tools/verify_window_packing.py`: exact-arithmetic verifier of the window packing certificate (coverage, rounded integer certificate on `201 ≤ n ≤ 1000`, analytic tail), of the exact optimality of the layer coefficients (LP duality with an explicit rounded-down rational dual vector checked in exact arithmetic), of the exact layer barrier at `q = 7`, and of a compact 72-parameter modular certificate for `q = 7`, with 10 planted negative controls.
3. `Erdos542/Witnesses.lean`: five witness theorems for the window packing regime and for the remaining regime `min A ≥ 7`.
4. `verify.sh`: the Lean gate audits 44 declarations (2 upstream `rfl` bridges, 15 compared public theorems, 15 backing `_thm` theorems, 12 witness theorems).

These additions change no statement or proof of the 13 earlier compared theorems. They were verified mechanically (`lake build`, `leanchecker`, out-of-band axiom audit, Comparator, `con-ron`, `nanoda`, and the exact-arithmetic verifier) and examined by the two cross-family reviews described under **Evidence Labels**.

---

## How to Verify

Run the single end-to-end verification script (checks statement & upstream SHA-256 identity with 6 planted negative controls, `Challenge.lean` elaboration with exactly 15 `sorry` holes, zero-warning `lake build Erdos542 Solution`, `scripts/lean_gate.py` source scan + `leanchecker` replay + out-of-band axiom audit on all 44 declarations, `tools/verify_542.py` exact-arithmetic verification + 9 planted negative controls, `tools/verify_window_packing.py` exact-arithmetic verification of the window packing certificate, the layer-LP optimality and barrier statements, and a compact modular certificate for `q = 7` + 10 planted negative controls, and `SHA256SUMS` completeness):

```sh
bash verify.sh
```

---

## AI Involvement

- **Proof design, Lean 4 authoring, and exact-arithmetic verification tooling:** AI agents (Gemini and GLM model families) under the supervision of Nicolas Fernando Martini, who selected the target, oversaw verification and prior-work auditing, and authorized publication. The window packing module and its verifier were authored by a GLM 5.4 AI agent session on 23–24 December 2026; the same model family added the five witness theorems of `v0.2.0` and applied the documentation and metadata corrections on 24 December 2026. All of it is verified by Lean's kernel, `leanchecker`, Comparator, the two second kernels, and the exact-arithmetic verifiers, not by AI self-report.
- **Independent cross-family reviews:** On the frozen `v4.34.1` snapshot: proof-blind statement check (`MATCH / NON-VACUOUS`, Grok family, 2026-12-23) and blind adversarial review (`NO OBJECTION FOUND` after three documentation-only precision passes, GLM family, 2026-12-23). On the `v0.2.0` candidate: proof-blind statement check (`MATCH / NON-VACUOUS` for all 15 compared statements; `LOCAL FIXES NEEDED` on documentation, Gemini family, 2026-12-24) and blind adversarial review with independent kernel replays (no mathematical or verification defect; `LOCAL CORRECTIONS NEEDED` on wording and metadata, Gemini family, 2026-12-24).
- **Trust base:** All mathematical claims rest on Lean 4's kernel, `leanchecker`, Comparator, and independent second-kernel replay (`con-ron`, `nanoda`) of all 15 compared theorems, not on AI outputs.

---

## License

Apache License 2.0 (see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE)).
