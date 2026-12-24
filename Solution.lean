module

public import Erdos542

/-!
# Solution: Erdős Problem #542 (LCM-Free Sets and Reciprocal Sums)

Proves all fifteen theorems stated in `Challenge.lean` by delegating to their `_thm` backing
theorems in `Erdos542/Main.lean`, `Erdos542/Witnesses.lean`, and `Erdos542/WindowPacking.lean`,
over `Erdos542Proof.IsLcmFree`
(`Erdos542/Defs.lean`).

There is no `sorry`, `admit`, or `native_decide` in this file or in any module it imports, and
every theorem depends at most on the three standard axioms `propext`, `Classical.choice`, and
`Quot.sound`. `Erdos542/Upstream.lean` proves by `rfl` that `Erdos542Proof.IsLcmFree` and
`Erdos542Proof.uncovered` coincide definitionally with the upstream definitions in
`FormalConjectures/ErdosProblems/542.lean`. The full conjecture `erdos_542.variants.only_two`
(for all `n`) remains open and is not claimed here.
-/

@[expose] public section

namespace Erdos542Proof

/-- Proved from `only_two_of_min_le_four_thm` (`Erdos542/Main.lean`). -/
theorem only_two_of_min_le_four (n : ℕ) (A : Finset ℕ) (hA : IsLcmFree n A)
    (hmin : ∃ a ∈ A, a ≤ 4) (hsum : 1 < ∑ a ∈ A, (1 : ℝ) / a) :
    A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11} :=
  only_two_of_min_le_four_thm n A hA hmin hsum

/-- Proved from `only_two_of_min_le_six_thm` (`Erdos542/Main.lean`). -/
theorem only_two_of_min_le_six (n : ℕ) (A : Finset ℕ) (hA : IsLcmFree n A)
    (hmin : ∃ a ∈ A, a ≤ 6) (hsum : 1 < ∑ a ∈ A, (1 : ℝ) / a) :
    A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11} :=
  only_two_of_min_le_six_thm n A hA hmin hsum

/-- Proved from `sum_lt_one_of_mem_le_six_thm` (`Erdos542/WindowPacking.lean`). -/
theorem sum_lt_one_of_mem_le_six (n : ℕ) (A : Finset ℕ) (hA : IsLcmFree n A) (hn : 1001 ≤ n)
    (q : ℕ) (hq : q ∈ A) (hq2 : 2 ≤ q) (hq6 : q ≤ 6) : ∑ a ∈ A, (1 : ℝ) / a < 1 :=
  sum_lt_one_of_mem_le_six_thm n A hA hn q hq hq2 hq6

/-- Proved from `only_two_of_le_200_thm` (`Erdos542/Main.lean`). -/
theorem only_two_of_le_200 (n : ℕ) (hn : n ≤ 200) (A : Finset ℕ) (hA : IsLcmFree n A)
    (hsum : 1 < ∑ a ∈ A, (1 : ℝ) / a) :
    (n = 5 ∧ A = {2, 3, 5}) ∨ (n = 11 ∧ A = {3, 4, 5, 7, 11}) :=
  only_two_of_le_200_thm n hn A hA hsum

/-- Proved from `classification_ge_chen_thm` (`Erdos542/Main.lean`). -/
theorem classification_ge_chen (n : ℕ) (A : Finset ℕ) (hA : IsLcmFree n A)
    (hsum : 1 / 3 + 1 / 4 + 1 / 5 + 1 / 7 + 1 / 11 ≤ ∑ a ∈ A, (1 : ℝ) / a) :
    (n = 5 ∧ A = {2, 3, 5}) ∨ (n = 11 ∧ A = {3, 4, 5, 7, 11}) :=
  classification_ge_chen_thm n A hA hsum

/-- Proved from `chen_for_all_gt_eleven_thm` (`Erdos542/Main.lean`). -/
theorem chen_for_all_gt_eleven (n : ℕ) (hn : 11 < n) (A : Finset ℕ) (hA : IsLcmFree n A) :
    ∑ a ∈ A, (1 : ℝ) / a < 1 / 3 + 1 / 4 + 1 / 5 + 1 / 7 + 1 / 11 :=
  chen_for_all_gt_eleven_thm n hn A hA

/-- Proved from `erdos_542.variants.chen_thm` (`Erdos542/Main.lean`). -/
theorem erdos_542.variants.chen (n : ℕ) (hn : 172509 < n) (A : Finset ℕ) (hA : IsLcmFree n A) :
    ∑ a ∈ A, (1 : ℝ) / a < 1 / 3 + 1 / 4 + 1 / 5 + 1 / 7 + 1 / 11 :=
  erdos_542.variants.chen_thm n hn A hA

/-- Proved from `erdos_542.variants.sharp_thm` (`Erdos542/Main.lean`). -/
theorem erdos_542.variants.sharp :
    IsLcmFree 5 {2, 3, 5} ∧ ∑ a ∈ ({2, 3, 5} : Finset ℕ), (1 : ℝ) / a = 31 / 30 :=
  erdos_542.variants.sharp_thm

/-- Proved from `frontier_lt_10079_thm` (`Erdos542/Main.lean`). -/
theorem frontier_lt_10079 (n : ℕ) (hn : 37650 ≤ n) (A : Finset ℕ) (hA : IsLcmFree n A) :
    ∑ a ∈ A, (1 : ℝ) / a < 10079 / 10000 :=
  frontier_lt_10079_thm n hn A hA

/-- Proved from `frontier_lt_10070_thm` (`Erdos542/Main.lean`). -/
theorem frontier_lt_10070 (n : ℕ) (hn : 68800 ≤ n) (A : Finset ℕ) (hA : IsLcmFree n A) :
    ∑ a ∈ A, (1 : ℝ) / a < 1007 / 1000 :=
  frontier_lt_10070_thm n hn A hA

/-- Proved from `frontier_lt_10065_thm` (`Erdos542/Main.lean`). -/
theorem frontier_lt_10065 (n : ℕ) (hn : 127400 ≤ n) (A : Finset ℕ) (hA : IsLcmFree n A) :
    ∑ a ∈ A, (1 : ℝ) / a < 10065 / 10000 :=
  frontier_lt_10065_thm n hn A hA

/-- Proved from `isLcmFree_eleven_thm` (`Erdos542/Witnesses.lean`). -/
theorem isLcmFree_eleven : IsLcmFree 11 {3, 4, 5, 7, 11} :=
  isLcmFree_eleven_thm

/-- Proved from `sum_eleven_eq_rat_thm` (`Erdos542/Witnesses.lean`). -/
theorem sum_eleven_eq_rat :
    ∑ a ∈ ({3, 4, 5, 7, 11} : Finset ℕ), (1 : ℝ) / a = 4699 / 4620 :=
  sum_eleven_eq_rat_thm

/-- Proved from `not_isLcmFree_six_two_three_five_thm` (`Erdos542/Witnesses.lean`). -/
theorem not_isLcmFree_six_two_three_five : ¬ IsLcmFree 6 {2, 3, 5} :=
  not_isLcmFree_six_two_three_five_thm

/-- Proved from `isLcmFree_nineteen_min_five_thm` (`Erdos542/Witnesses.lean`). -/
theorem isLcmFree_nineteen_min_five :
    IsLcmFree 19 {5, 7, 8, 9, 11, 12, 13, 17, 19} :=
  isLcmFree_nineteen_min_five_thm

end Erdos542Proof

end
