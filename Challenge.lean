module

public import Mathlib

/-!
# Challenge: Erdős Problem #542 (LCM-Free Sets and Reciprocal Sums)

[Erdős Problem #542](https://www.erdosproblems.com/542) asks about sets `A ⊆ {1, …, n}` with
`lcm(a, b) > n` for all distinct `a, b ∈ A` (`IsLcmFree n A`). In
[`FormalConjectures/ErdosProblems/542.lean`](https://github.com/google-deepmind/formal-conjectures/blob/2b2948b71928c7ed08fd6f32622d83f8379fc77b/FormalConjectures/ErdosProblems/542.lean)
of `google-deepmind/formal-conjectures` (commit `2b2948b71928c7ed08fd6f32622d83f8379fc77b`),
the solved threshold statement `erdos_542.variants.chen` (`n > 172,509`), the sharpness statement
`erdos_542.variants.sharp` (`{2, 3, 5}` at `n = 5`), and the open conjecture
`erdos_542.variants.only_two` (that `{2, 3, 5}` and `{3, 4, 5, 7, 11}` are the only sets with
`∑ a ∈ A, 1/a > 1`) are stated over `Erdos542.IsLcmFree`.
**The full conjecture `erdos_542.variants.only_two` (for all `n`) remains open and is not claimed here.**

This file states fifteen theorems proved in `Solution.lean`, each left as a `sorry` hole here.
The single definition `IsLcmFree` is copied word for word from `Erdos542/Defs.lean` (and matches
upstream `Erdos542.IsLcmFree` word for word), so this file imports `Mathlib` only:

* Unconditional small-minimum classification (`only_two_of_min_le_four`) for all `n : ℕ`, extended
  to `min A ≤ 6` (`only_two_of_min_le_six`), and its uniform quantitative form
  (`sum_lt_one_of_mem_le_six`: `∑ 1/a < 1` for `n ≥ 1001`).
* Complete finite verification of `only_two` for all `n ≤ 200` (`only_two_of_le_200`).
* Global classification of all LCM-free sets with `∑ 1/a ≥ 1/3 + 1/4 + 1/5 + 1/7 + 1/11 = 4699/4620`
  (`classification_ge_chen`), sharp `n > 11` Chen threshold (`chen_for_all_gt_eleven`), and exact
  upstream `erdos_542.variants.chen` and `erdos_542.variants.sharp`.
* Explicit pure-kernel upper bounds `< 1.0079` (`n ≥ 37,650`), `< 1.007` (`n ≥ 68,800`), and
  `< 1.0065` (`n ≥ 127,400`).
* Concrete positive and negative non-vacuity witnesses (`isLcmFree_eleven`, `sum_eleven_eq_rat`,
  `not_isLcmFree_six_two_three_five`, `isLcmFree_nineteen_min_five`).
-/

@[expose] public section

namespace Erdos542Proof

/-- A set `A ⊆ {1, …, n}` such that `lcm(a, b) > n` for all distinct `a, b ∈ A`. -/
def IsLcmFree (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 n ∧ (A : Set ℕ).Pairwise fun a b ↦ n < Nat.lcm a b

/-- Unconditional classification for ALL `n : ℕ` whenever `A` contains an element `≤ 4`. -/
theorem only_two_of_min_le_four (n : ℕ) (A : Finset ℕ) (hA : IsLcmFree n A)
    (hmin : ∃ a ∈ A, a ≤ 4) (hsum : 1 < ∑ a ∈ A, (1 : ℝ) / a) :
    A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11} := by
  sorry

/-- Unconditional classification for ALL `n : ℕ` whenever `A` contains an element `≤ 6`. -/
theorem only_two_of_min_le_six (n : ℕ) (A : Finset ℕ) (hA : IsLcmFree n A)
    (hmin : ∃ a ∈ A, a ≤ 6) (hsum : 1 < ∑ a ∈ A, (1 : ℝ) / a) :
    A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11} := by
  sorry

/-- Uniform quantitative form: any LCM-free set containing an element `q ∈ {2, …, 6}` has
reciprocal sum `< 1` as soon as `n ≥ 1001`. -/
theorem sum_lt_one_of_mem_le_six (n : ℕ) (A : Finset ℕ) (hA : IsLcmFree n A) (hn : 1001 ≤ n)
    (q : ℕ) (hq : q ∈ A) (hq2 : 2 ≤ q) (hq6 : q ≤ 6) : ∑ a ∈ A, (1 : ℝ) / a < 1 := by
  sorry

/-- Exact classification of all LCM-free sets with `∑ 1/a > 1` for every `n ≤ 200`. -/
theorem only_two_of_le_200 (n : ℕ) (hn : n ≤ 200) (A : Finset ℕ) (hA : IsLcmFree n A)
    (hsum : 1 < ∑ a ∈ A, (1 : ℝ) / a) :
    (n = 5 ∧ A = {2, 3, 5}) ∨ (n = 11 ∧ A = {3, 4, 5, 7, 11}) := by
  sorry

/-- Global classification for ALL `n : ℕ` of every LCM-free set with `∑ 1/a ≥ 4699/4620`. -/
theorem classification_ge_chen (n : ℕ) (A : Finset ℕ) (hA : IsLcmFree n A)
    (hsum : 1 / 3 + 1 / 4 + 1 / 5 + 1 / 7 + 1 / 11 ≤ ∑ a ∈ A, (1 : ℝ) / a) :
    (n = 5 ∧ A = {2, 3, 5}) ∨ (n = 11 ∧ A = {3, 4, 5, 7, 11}) := by
  sorry

/-- Sharpest possible threshold (`n > 11`) for Chen's 1996 inequality. -/
theorem chen_for_all_gt_eleven (n : ℕ) (hn : 11 < n) (A : Finset ℕ) (hA : IsLcmFree n A) :
    ∑ a ∈ A, (1 : ℝ) / a < 1 / 3 + 1 / 4 + 1 / 5 + 1 / 7 + 1 / 11 := by
  sorry

/-- Exact upstream statement `erdos_542.variants.chen` from FormalConjectures. -/
theorem erdos_542.variants.chen (n : ℕ) (hn : 172509 < n) (A : Finset ℕ) (hA : IsLcmFree n A) :
    ∑ a ∈ A, (1 : ℝ) / a < 1 / 3 + 1 / 4 + 1 / 5 + 1 / 7 + 1 / 11 := by
  sorry

/-- Exact upstream statement `erdos_542.variants.sharp` from FormalConjectures. -/
theorem erdos_542.variants.sharp :
    IsLcmFree 5 {2, 3, 5} ∧ ∑ a ∈ ({2, 3, 5} : Finset ℕ), (1 : ℝ) / a = 31 / 30 := by
  sorry

/-- Explicit pure-kernel upper bound strictly below `1.0079` for all `n ≥ 37,650`. -/
theorem frontier_lt_10079 (n : ℕ) (hn : 37650 ≤ n) (A : Finset ℕ) (hA : IsLcmFree n A) :
    ∑ a ∈ A, (1 : ℝ) / a < 10079 / 10000 := by
  sorry

/-- Explicit pure-kernel upper bound strictly below `1.007` for all `n ≥ 68,800`. -/
theorem frontier_lt_10070 (n : ℕ) (hn : 68800 ≤ n) (A : Finset ℕ) (hA : IsLcmFree n A) :
    ∑ a ∈ A, (1 : ℝ) / a < 1007 / 1000 := by
  sorry

/-- Explicit pure-kernel upper bound strictly below `1.0065` for all `n ≥ 127,400`. -/
theorem frontier_lt_10065 (n : ℕ) (hn : 127400 ≤ n) (A : Finset ℕ) (hA : IsLcmFree n A) :
    ∑ a ∈ A, (1 : ℝ) / a < 10065 / 10000 := by
  sorry

/-- Positive witness: `{3, 4, 5, 7, 11}` is LCM-free for `n = 11`. -/
theorem isLcmFree_eleven : IsLcmFree 11 {3, 4, 5, 7, 11} := by
  sorry

/-- Exact rational sum `4699 / 4620` of `{3, 4, 5, 7, 11}`. -/
theorem sum_eleven_eq_rat :
    ∑ a ∈ ({3, 4, 5, 7, 11} : Finset ℕ), (1 : ℝ) / a = 4699 / 4620 := by
  sorry

/-- Negative witness: `{2, 3, 5}` is not LCM-free for `n = 6` (`lcm(2, 3) = 6 ≤ 6`). -/
theorem not_isLcmFree_six_two_three_five : ¬ IsLcmFree 6 {2, 3, 5} := by
  sorry

/-- Non-vacuity witness with `min A ≥ 5`: `{5, 7, 8, 9, 11, 12, 13, 17, 19}` at `n = 19`. -/
theorem isLcmFree_nineteen_min_five :
    IsLcmFree 19 {5, 7, 8, 9, 11, 12, 13, 17, 19} := by
  sorry

end Erdos542Proof

end
