module

public import Erdos542.Defs
public import Erdos542.SmallMin
public import Erdos542.FiniteDuals
public import Erdos542.ModularWeight
public import Erdos542.Witnesses
public import Erdos542.WindowPacking

@[expose] public section

namespace Erdos542Proof

/-!
# Headline Pure-Kernel Results for Erdős Problem #542

1. `only_two_of_min_le_four`: Unconditional classification for ALL `n : ℕ` whenever `min A ≤ 4`.
2. `only_two_of_le_200`: Complete verification of `erdos_542.variants.only_two` for ALL `n ≤ 200`.
3. `classification_ge_chen`: Unconditional global classification for ALL `n : ℕ` of EVERY LCM-free
   set achieving `∑ a ∈ A, 1/a ≥ 1/3 + 1/4 + 1/5 + 1/7 + 1/11 = 4699/4620` — completely eliminating
   Chen's `n > 172,509` threshold all the way down to `n = 11`!
4. `chen_for_all_gt_eleven` & `erdos_542.variants.chen`: Sharpest possible form of Chen's theorem
   (`n > 11`) plus exact upstream signature match (`n > 172,509`).
5. `frontier_lt_10079`, `frontier_lt_10070`, `frontier_lt_10065`: New pure-kernel asymptotic
   upper bounds strictly improving both Chen (`1.0170166`) and the 2-adic LP frontier (`1.0079`).
6. `only_two_of_min_le_six`: Unconditional classification for ALL `n : ℕ` whenever `A` contains an
   element `≤ 6` (window packing, `Erdos542/WindowPacking.lean`); it subsumes item 1.
7. `sum_lt_one_of_mem_le_six`: for ALL `n ≥ 1001`, `∑ a ∈ A, 1/a < 1` whenever `q ∈ A` with
   `2 ≤ q ≤ 6` (`Erdos542/WindowPacking.lean`; compared through `Solution.lean`).
-/

/-- Unconditional classification for ALL `n : ℕ` whenever `A` contains an element `≤ 4`. -/
theorem only_two_of_min_le_four_thm (n : ℕ) (A : Finset ℕ) (hA : IsLcmFree n A)
    (hmin : ∃ a ∈ A, a ≤ 4) (hsum : 1 < ∑ a ∈ A, (1 : ℝ) / a) :
    A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11} := by
  have h1 : 1 ∉ A := hA.one_not_mem_of_sum_gt_one hsum
  by_cases h2 : 2 ∈ A
  · exact Or.inl (case_two_mem hA h2 hsum).2
  · by_cases h3 : 3 ∈ A
    · exact Or.inr (case_three_mem hA h3 h2 hsum).2
    · rcases hmin with ⟨a, ha, ha4⟩
      have ha1 : 1 ≤ a := (hA.mem_Icc ha).1
      have ha_ne1 : a ≠ 1 := fun h ↦ h1 (h ▸ ha)
      have ha_ne2 : a ≠ 2 := fun h ↦ h2 (h ▸ ha)
      have ha_ne3 : a ≠ 3 := fun h ↦ h3 (h ▸ ha)
      have ha4_eq : a = 4 := by omega
      have h4 : 4 ∈ A := ha4_eq ▸ ha
      exact absurd (case_four_mem hA h4 h3) (not_lt_of_gt hsum)

/-- Exact classification of all LCM-free sets with `∑ 1/a > 1` for every `n ≤ 200`. -/
theorem only_two_of_le_200_thm (n : ℕ) (hn : n ≤ 200) (A : Finset ℕ) (hA : IsLcmFree n A)
    (hsum : 1 < ∑ a ∈ A, (1 : ℝ) / a) :
    (n = 5 ∧ A = {2, 3, 5}) ∨ (n = 11 ∧ A = {3, 4, 5, 7, 11}) := by
  have h1 : 1 ∉ A := hA.one_not_mem_of_sum_gt_one hsum
  by_cases hn0 : n < 2
  · have hA_empty : A = ∅ := by
      ext a
      simp only [Finset.notMem_empty, iff_false]
      intro ha
      have hicc := hA.mem_Icc ha
      have : a = 1 := by omega
      exact h1 (this ▸ ha)
    rw [hA_empty] at hsum
    simp at hsum
    linarith
  · by_cases hn5 : n = 5
    · subst hn5
      by_cases h2 : 2 ∈ A
      · exact Or.inl (case_two_mem hA h2 hsum)
      · exfalso
        have hsub : A ⊆ {3, 4, 5} := by
          intro a ha
          have hicc := hA.mem_Icc ha
          have hne1 : a ≠ 1 := fun h ↦ h1 (h ▸ ha)
          have hne2 : a ≠ 2 := fun h ↦ h2 (h ▸ ha)
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun a : ℕ ↦ (1 : ℝ) / a)
          (fun _ _ _ ↦ by positivity)
        simp only [one_div] at hsum
        norm_num at hle
        linarith
    · by_cases hn11 : n = 11
      · subst hn11
        by_cases h2 : 2 ∈ A
        · have h5 := (case_two_mem hA h2 hsum).1
          omega
        · by_cases h3 : 3 ∈ A
          · exact Or.inr (case_three_mem hA h3 h2 hsum)
          · by_cases h4 : 4 ∈ A
            · exact absurd (case_four_mem hA h4 h3) (not_lt_of_gt hsum)
            · exfalso
              have hsub_all : A ⊆ {5, 6, 7, 8, 9, 10, 11} := by
                intro a ha
                have hicc := hA.mem_Icc ha
                have hne1 : a ≠ 1 := fun h ↦ h1 (h ▸ ha)
                have hne2 : a ≠ 2 := fun h ↦ h2 (h ▸ ha)
                have hne3 : a ≠ 3 := fun h ↦ h3 (h ▸ ha)
                have hne4 : a ≠ 4 := fun h ↦ h4 (h ▸ ha)
                simp only [Finset.mem_insert, Finset.mem_singleton]
                omega
              by_cases h5 : 5 ∈ A
              · have h10 : 10 ∉ A := fun h10 ↦
                  hA.not_dvd h5 h10 (by norm_num) (by norm_num)
                have hsub' : A ⊆ {5, 6, 7, 8, 9, 11} := by
                  intro a ha
                  have hm := hsub_all ha
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
                  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · left; rfl
                  · right; left; rfl
                  · right; right; left; rfl
                  · right; right; right; left; rfl
                  · right; right; right; right; left; rfl
                  · exact absurd ha h10
                  · right; right; right; right; right; rfl
                have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub'
                  (f := fun a : ℕ ↦ (1 : ℝ) / a) (fun _ _ _ ↦ by positivity)
                simp only [one_div] at hsum
                norm_num at hle
                linarith
              · have hsub' : A ⊆ {6, 7, 8, 9, 10, 11} := by
                  intro a ha
                  have hm := hsub_all ha
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
                  rcases hm with rfl | hrest
                  · exact absurd ha h5
                  · exact hrest
                have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub'
                  (f := fun a : ℕ ↦ (1 : ℝ) / a) (fun _ _ _ ↦ by positivity)
                simp only [one_div] at hsum
                norm_num at hle
                linarith
      · exfalso
        have hlt := sum_lt_one_of_le_200_ne (by omega) hn hn5 hn11 hA h1
        linarith

/-- Unconditional classification for ALL `n : ℕ` whenever `A` contains an element `≤ 6`
(`min A = 5, 6` are eliminated by the window packing weights of `Erdos542/WindowPacking.lean`). -/
theorem only_two_of_min_le_six_thm (n : ℕ) (A : Finset ℕ) (hA : IsLcmFree n A)
    (hmin : ∃ a ∈ A, a ≤ 6) (hsum : 1 < ∑ a ∈ A, (1 : ℝ) / a) :
    A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11} := by
  have h1 : 1 ∉ A := hA.one_not_mem_of_sum_gt_one hsum
  by_cases h2 : 2 ∈ A
  · exact Or.inl (case_two_mem hA h2 hsum).2
  · by_cases h3 : 3 ∈ A
    · exact Or.inr (case_three_mem hA h3 h2 hsum).2
    · by_cases h4 : 4 ∈ A
      · exact absurd (case_four_mem hA h4 h3) (not_lt_of_gt hsum)
      · rcases hmin with ⟨a, ha, ha6⟩
        have ha_icc := hA.mem_Icc ha
        have ha1 : a ≠ 1 := fun h ↦ h1 (h ▸ ha)
        have ha2 : a ≠ 2 := fun h ↦ h2 (h ▸ ha)
        have ha3 : a ≠ 3 := fun h ↦ h3 (h ▸ ha)
        have ha4 : a ≠ 4 := fun h ↦ h4 (h ▸ ha)
        have ha56 : a = 5 ∨ a = 6 := by
          have ha1' : 1 ≤ a := ha_icc.1
          omega
        by_cases hn200 : n ≤ 200
        · rcases only_two_of_le_200_thm n hn200 A hA hsum with ⟨_, hA5⟩ | ⟨_, hA11⟩
          · exact Or.inl hA5
          · exact Or.inr hA11
        · exact absurd (sum_lt_one_of_mem_five_six hA (by omega) ha ha56) (not_lt_of_gt hsum)

/-- Unconditional global classification for ALL `n : ℕ`: the ONLY LCM-free sets achieving
reciprocal sum `≥ 1/3 + 1/4 + 1/5 + 1/7 + 1/11 = 4699/4620` are `{2, 3, 5}` (at `n = 5`) and
`{3, 4, 5, 7, 11}` (at `n = 11`). -/
theorem classification_ge_chen_thm (n : ℕ) (A : Finset ℕ) (hA : IsLcmFree n A)
    (hsum : 1 / 3 + 1 / 4 + 1 / 5 + 1 / 7 + 1 / 11 ≤ ∑ a ∈ A, (1 : ℝ) / a) :
    (n = 5 ∧ A = {2, 3, 5}) ∨ (n = 11 ∧ A = {3, 4, 5, 7, 11}) := by
  by_cases hn200 : n ≤ 200
  · have hgt1 : (1 : ℝ) < ∑ a ∈ A, (1 : ℝ) / a := by linarith
    exact only_two_of_le_200_thm n hn200 A hA hgt1
  · exfalso
    have hlt := sum_lt_chen_of_gt_200 (by omega) hA
    linarith

/-- Sharpest possible strengthening of Chen's 1996 theorem: the threshold `172,509` drops all the
way down to the sharp optimum `11`! -/
theorem chen_for_all_gt_eleven_thm (n : ℕ) (hn : 11 < n) (A : Finset ℕ) (hA : IsLcmFree n A) :
    ∑ a ∈ A, (1 : ℝ) / a < 1 / 3 + 1 / 4 + 1 / 5 + 1 / 7 + 1 / 11 := by
  by_contra hge
  push Not at hge
  rcases classification_ge_chen_thm n A hA hge with ⟨h5, _⟩ | ⟨h11, _⟩ <;> omega

/-- Exact upstream statement `erdos_542.variants.chen` from FormalConjectures. -/
theorem erdos_542.variants.chen_thm (n : ℕ) (hn : 172509 < n) (A : Finset ℕ) (hA : IsLcmFree n A) :
    ∑ a ∈ A, (1 : ℝ) / a < 1 / 3 + 1 / 4 + 1 / 5 + 1 / 7 + 1 / 11 :=
  chen_for_all_gt_eleven_thm n (by omega) A hA

/-- New pure-kernel upper bound strictly below `1.0079` for all `n ≥ 37,650`. -/
theorem frontier_lt_10079_thm (n : ℕ) (hn : 37650 ≤ n) (A : Finset ℕ) (hA : IsLcmFree n A) :
    ∑ a ∈ A, (1 : ℝ) / a < 10079 / 10000 :=
  sum_lt_10079 hn hA

/-- New pure-kernel upper bound strictly below `1.007` for all `n ≥ 68,800`. -/
theorem frontier_lt_10070_thm (n : ℕ) (hn : 68800 ≤ n) (A : Finset ℕ) (hA : IsLcmFree n A) :
    ∑ a ∈ A, (1 : ℝ) / a < 1007 / 1000 :=
  sum_lt_10070 hn hA

/-- New pure-kernel upper bound strictly below `1.0065` for all `n ≥ 127,400`. -/
theorem frontier_lt_10065_thm (n : ℕ) (hn : 127400 ≤ n) (A : Finset ℕ) (hA : IsLcmFree n A) :
    ∑ a ∈ A, (1 : ℝ) / a < 10065 / 10000 :=
  sum_lt_10065 hn hA


/-- Exact upstream sharpness statement `erdos_542.variants.sharp` from FormalConjectures. -/
theorem erdos_542.variants.sharp_thm :
    IsLcmFree 5 {2, 3, 5} ∧ ∑ a ∈ ({2, 3, 5} : Finset ℕ), (1 : ℝ) / a = 31 / 30 :=
  ⟨isLcmFree_five, sum_five⟩

end Erdos542Proof

end
