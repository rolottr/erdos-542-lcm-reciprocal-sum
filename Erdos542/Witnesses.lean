module

public import Erdos542.Defs

@[expose] public section

namespace Erdos542Proof

/-!
# Non-vacuity and sharpness witnesses for Erdős Problem #542

Concrete positive and negative witnesses for `IsLcmFree n A`, proving non-vacuity of all
hypotheses in `Erdos542.Main` and matching the upstream sharpness statement for `{2, 3, 5}`
and the second extremal set `{3, 4, 5, 7, 11}`.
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

end Erdos542Proof

end
