module

public import Erdos542.Defs
public import Erdos542.WindowPacking

@[expose] public section

namespace Erdos542Proof

/-!
# Non-vacuity and sharpness witnesses for Erdős Problem #542

Concrete positive and negative witnesses for `IsLcmFree n A`, proving non-vacuity of all
hypotheses in `Erdos542.Main` and of the uniform window-packing theorem
`sum_lt_one_of_mem_le_six` (`Erdos542/WindowPacking.lean`), and matching the upstream sharpness
statement for `{2, 3, 5}` and the second extremal set `{3, 4, 5, 7, 11}`.
-/

lemma pairwise_lcm_gt_of_forall {n : ℕ} {A : Finset ℕ}
    (h : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) :
    (A : Set ℕ).Pairwise fun a b ↦ n < Nat.lcm a b :=
  fun a ha b hb hab ↦ h a ha b hb hab

theorem isLcmFree_five : IsLcmFree 5 {2, 3, 5} := by
  refine ⟨by decide, pairwise_lcm_gt_of_forall (by decide)⟩

theorem sum_five : ∑ a ∈ ({2, 3, 5} : Finset ℕ), (1 : ℝ) / a = 31 / 30 := by
  norm_num

theorem sum_five_gt_one : (1 : ℝ) < ∑ a ∈ ({2, 3, 5} : Finset ℕ), (1 : ℝ) / a := by
  rw [sum_five]; norm_num

theorem isLcmFree_eleven_thm : IsLcmFree 11 {3, 4, 5, 7, 11} := by
  refine ⟨by decide, pairwise_lcm_gt_of_forall (by decide)⟩

theorem sum_eleven :
    ∑ a ∈ ({3, 4, 5, 7, 11} : Finset ℕ), (1 : ℝ) / a =
      1 / 3 + 1 / 4 + 1 / 5 + 1 / 7 + 1 / 11 := by
  norm_num

theorem sum_eleven_eq_rat_thm :
    ∑ a ∈ ({3, 4, 5, 7, 11} : Finset ℕ), (1 : ℝ) / a = 4699 / 4620 := by
  norm_num

theorem sum_eleven_gt_one :
    (1 : ℝ) < ∑ a ∈ ({3, 4, 5, 7, 11} : Finset ℕ), (1 : ℝ) / a := by
  rw [sum_eleven_eq_rat_thm]; norm_num

theorem isLcmFree_one : IsLcmFree 1 {1} := by
  refine ⟨by decide, pairwise_lcm_gt_of_forall (by decide)⟩

theorem sum_one : ∑ a ∈ ({1} : Finset ℕ), (1 : ℝ) / a = 1 := by
  norm_num

/-- Non-example: `{2, 3, 5}` is NOT LCM-free for `n = 6` because `lcm(2, 3) = 6 ≤ 6`. -/
theorem not_isLcmFree_six_two_three_five_thm : ¬ IsLcmFree 6 {2, 3, 5} := by
  intro h
  have hlt := h.lcm_gt (a := 2) (b := 3) (by decide) (by decide) (by decide)
  norm_num at hlt

/-- Non-vacuity witness for `min A ≥ 5` (`n = 19`, pairwise LCMs all `≥ 24 > 19`). -/
theorem isLcmFree_nineteen_min_five_thm :
    IsLcmFree 19 {5, 7, 8, 9, 11, 12, 13, 17, 19} := by
  refine ⟨by decide, pairwise_lcm_gt_of_forall (by decide)⟩

/-! ### Witnesses for the `v0.2.0` window-packing regime and the remaining regime -/

/-- Containment in `Finset.Icc 1 n` from explicit bounds on the elements (themselves proved by
`decide`). Used for the large `n` below in place of a `decide` proof of `A ⊆ Finset.Icc 1 n`, which has
to unfold all `n` elements of the interval and exceeds the default recursion depth at `n = 1001`. -/
lemma subset_Icc_one_of_bounds {n : ℕ} {A : Finset ℕ} (h : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n) :
    A ⊆ Finset.Icc 1 n := by
  intro a ha
  exact Finset.mem_Icc.mpr (h a ha)

/-- `{6, 1001}` is LCM-free at `n = 1001` (`lcm(6, 1001) = 6006 > 1001`): a set with `min A = 6`
inside the uniform window-packing regime. -/
theorem isLcmFree_thousand_one_six : IsLcmFree 1001 {6, 1001} := by
  refine ⟨subset_Icc_one_of_bounds (by decide), pairwise_lcm_gt_of_forall (by decide)⟩

/-- `6 ∈ {6, 1001}`. -/
theorem six_mem_thousand_one_six : (6 : ℕ) ∈ ({6, 1001} : Finset ℕ) := by decide

/-- Exact reciprocal sum `1007 / 6006` of `{6, 1001}`. -/
theorem sum_thousand_one_six_eq_rat :
    ∑ a ∈ ({6, 1001} : Finset ℕ), (1 : ℝ) / a = 1007 / 6006 := by
  norm_num

/-- Concrete instance of `sum_lt_one_of_mem_le_six`: its hypotheses `1001 ≤ n`, `IsLcmFree n A`,
`q ∈ A`, and `2 ≤ q ≤ 6` are jointly satisfiable (`n = 1001`, `A = {6, 1001}`, `q = 6`), so the
theorem is not vacuous. -/
theorem sum_thousand_one_six_lt_one : ∑ a ∈ ({6, 1001} : Finset ℕ), (1 : ℝ) / a < 1 :=
  sum_lt_one_of_mem_le_six_thm 1001 {6, 1001} isLcmFree_thousand_one_six (by norm_num)
    6 six_mem_thousand_one_six (by norm_num) (by norm_num)

/-- Non-vacuity witness for the remaining open regime `min A ≥ 7` (`n = 23`, pairwise LCMs all
`≥ 40 > 23`). -/
theorem isLcmFree_twenty_three_min_seven :
    IsLcmFree 23 {7, 8, 9, 10, 11, 13, 17, 19, 23} := by
  refine ⟨subset_Icc_one_of_bounds (by decide), pairwise_lcm_gt_of_forall (by decide)⟩

end Erdos542Proof

end
