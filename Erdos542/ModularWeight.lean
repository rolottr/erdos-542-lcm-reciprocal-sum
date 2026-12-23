module

public import Erdos542.Defs
public import Erdos542.ModularData3
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Erdos542Proof

open Erdos542Proof.Mod120

/-!
# `M = 120` Modular Weight-Packing Engine and Analytic/Finite Closure

Using the exact `M = 120`, `R = 11` harmonic-bucket certificate on `(1/2, 1]` from
`Erdos542.ModularCore` and `Erdos542.ModularData1..3`, we prove:
1. `w120_nonneg`: `0 ≤ w120 n m` for all `n, m`.
2. `w120_covers_all`: `(1 : ℝ) / a ≤ ∑ m ∈ multiples n a, w120 n m` for ALL `n` and ALL
   `a ∈ Finset.Icc 1 n` (via the exact 420-slot sweep-line for `n / a ≤ qPlain (divIdx (gcd a 120))`
   and the exact Möbius-ray analytical harmonic-vs-log bound for `n / a > qPlain (divIdx (gcd a 120))`).
3. `wtot_lt_chen_201_6717`: `∑ m ∈ Finset.Icc 1 n, w120 n m < 4699 / 4620` for all `201 ≤ n ≤ 6717`
   (simultaneously from the `ga = 1` upper sweep-line at `a = 1`).
4. Analytical total-weight upper bounds:
   - `sum_lt_chen_of_gt_200`: `200 < n → ∑ a ∈ A, 1/a < 1/3 + 1/4 + 1/5 + 1/7 + 1/11`
   - `sum_lt_10079`: `37650 ≤ n → ∑ a ∈ A, 1/a < 10079 / 10000`
   - `sum_lt_10070`: `68800 ≤ n → ∑ a ∈ A, 1/a < 1007 / 1000`
   - `sum_lt_10065`: `127400 ≤ n → ∑ a ∈ A, 1/a < 10065 / 10000`
-/

/-- The nonnegative `M = 120`, `R = 11` harmonic-bucket weight supported on `(n / 2, n]`. -/
noncomputable def w120 (n m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range 11,
    if tNum j * n < tDen j * m ∧ tDen (j + 1) * m ≤ tNum (j + 1) * n then
      (hVal j (divIdx (Nat.gcd m 120)) : ℝ) / ((S_CERT : ℝ) * (m : ℝ))
    else 0

lemma w120_nonneg (n m : ℕ) : 0 ≤ w120 n m := by
  apply Finset.sum_nonneg
  intro j _
  split_ifs <;> positivity

/-! ### Section 1: Divisor and GCD helpers for `M = 120` -/

lemma divIdx_lt_16 (d : ℕ) : divIdx d < 16 := by
  unfold divIdx
  split <;> omega

lemma divIdx_divVal {di : ℕ} (hdi : di < 16) : divIdx (divVal di) = di := by
  have h := List.all_eq_true.mp divIdx_divVal_ok di (List.mem_range.mpr hdi)
  simpa [beq_iff_eq] using h

lemma divVal_pos_dvd {di : ℕ} (hdi : di < 16) : 0 < divVal di ∧ divVal di ∣ 120 := by
  have h := List.all_eq_true.mp divVal_dvd_120_ok di (List.mem_range.mpr hdi)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.2, Nat.dvd_of_mod_eq_zero h.1⟩

lemma divVal_divIdx_of_dvd {d : ℕ} (hd0 : 0 < d) (hd : d ∣ 120) :
    divVal (divIdx d) = d := by
  have hd_le : d ≤ 120 := Nat.le_of_dvd (by norm_num) hd
  have h := List.all_eq_true.mp dvd_120_mem_divVal_ok d (List.mem_range.mpr (by omega))
  have hmod : 120 % d = 0 := Nat.mod_eq_zero_of_dvd hd
  have hne : d ≠ 0 := by omega
  simp [hne, hmod] at h
  exact h

lemma gcd_120_pos (a : ℕ) : 0 < Nat.gcd a 120 :=
  Nat.gcd_pos_of_pos_right a (by norm_num)

lemma gcd_mul_120 (k a : ℕ) :
    Nat.gcd (k * a) 120 = Nat.gcd (k * Nat.gcd a 120) 120 := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
    set d := Nat.gcd (k * a) 120
    have hd_ka : d ∣ k * a := Nat.gcd_dvd_left _ _
    have hd_120 : d ∣ 120 := Nat.gcd_dvd_right _ _
    have hd_pos : 0 < d := gcd_120_pos (k * a)
    set g := Nat.gcd d k
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k hd_pos
    have hcop : Nat.Coprime (d / g) (k / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hd_eq : d = g * (d / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d k)).symm
    have hk_eq : k = g * (k / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d k)).symm
    have hd'_dvd_ka : d / g ∣ (k / g) * a := by
      have : g * (d / g) ∣ g * ((k / g) * a) := by
        rw [← hd_eq, ← mul_assoc, ← hk_eq]; exact hd_ka
      exact (Nat.mul_dvd_mul_iff_left hg_pos).mp this
    have hd'_dvd_a : d / g ∣ a := hcop.dvd_of_dvd_mul_left hd'_dvd_ka
    have hd'_dvd_120 : d / g ∣ 120 := dvd_trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d k)) hd_120
    have hd'_dvd_ga : d / g ∣ Nat.gcd a 120 := Nat.dvd_gcd hd'_dvd_a hd'_dvd_120
    rw [hd_eq]
    exact mul_dvd_mul (Nat.gcd_dvd_right d k) hd'_dvd_ga
  · exact Nat.dvd_gcd
      (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.mul_dvd_mul_left k (Nat.gcd_dvd_left a 120)))
      (Nat.gcd_dvd_right _ _)

lemma dvd_mul_iff_div_gcd {d k a : ℕ} (hd0 : 0 < d) (hd120 : d ∣ 120) :
    d ∣ k * a ↔ (d / Nat.gcd d (Nat.gcd a 120)) ∣ k := by
  have hgcd_eq : Nat.gcd d a = Nat.gcd d (Nat.gcd a 120) := by
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left d a)
        (Nat.dvd_gcd (Nat.gcd_dvd_right d a) (dvd_trans (Nat.gcd_dvd_left d a) hd120))
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left a 120))
  rw [← hgcd_eq]
  set g := Nat.gcd d a
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left a hd0
  have hcop : Nat.Coprime (d / g) (a / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hd_eq : d = (d / g) * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left d a)).symm
  have ha_eq : a = (a / g) * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right d a)).symm
  constructor
  · intro h
    have h1 : (d / g) * g ∣ (k * (a / g)) * g := by
      rw [← hd_eq, mul_assoc, ← ha_eq]; exact h
    have h2 : d / g ∣ k * (a / g) := (Nat.mul_dvd_mul_iff_right hg_pos).mp h1
    exact hcop.dvd_of_dvd_mul_right h2
  · intro h
    rw [hd_eq, ha_eq, ← mul_assoc]
    exact Nat.mul_dvd_mul_right (dvd_mul_of_dvd_left h (a / g)) g

/-! ### Section 2: Exact 420-slot event representation and sweep-line soundness -/

noncomputable def evRealJ (ga t j : ℕ) : ℝ :=
  if stepVal j ∣ t then
    let k := t / stepVal j
    if 0 < k then (dhVal j (divIdx (Nat.gcd (k * ga) 120)) : ℝ) / ((S_CERT : ℝ) * (k : ℝ))
    else 0
  else 0

noncomputable def evReal (ga t : ℕ) : ℝ :=
  ∑ j ∈ Finset.range 12, evRealJ ga t j

lemma scale_int_eq : (SCALE_INT : ℝ) = (S_CERT : ℝ) * (B_SCALE : ℝ) := by
  norm_num [SCALE_INT, S_CERT, B_SCALE]

lemma int_ediv_le_real (a : ℤ) {k : ℕ} (hk : 0 < k) :
    ((a / (k : ℤ) : ℤ) : ℝ) * (k : ℝ) ≤ (a : ℝ) := by
  have hmod : (0 : ℤ) ≤ a % (k : ℤ) := Int.emod_nonneg a (by omega)
  have hmul : (k : ℤ) * (a / (k : ℤ)) ≤ a := by linarith [Int.mul_ediv_add_emod a (k : ℤ)]
  have hcast : (((k : ℤ) * (a / (k : ℤ)) : ℤ) : ℝ) ≤ (a : ℝ) := Int.cast_le.mpr hmul
  push_cast at hcast
  linarith

lemma real_le_int_cdiv (a : ℤ) {k : ℕ} (hk : 0 < k) :
    (a : ℝ) ≤ ((-((-a) / (k : ℤ)) : ℤ) : ℝ) * (k : ℝ) := by
  have h := int_ediv_le_real (-a) hk
  push_cast at h ⊢
  linarith

lemma evLoJ_le_evRealJ (ga t j : ℕ) :
    (evLoJ ga t j : ℝ) / (SCALE_INT : ℝ) ≤ evRealJ ga t j := by
  unfold evLoJ evRealJ
  have hdvd : (t % stepVal j == 0) = true ↔ stepVal j ∣ t := by
    rw [beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero]
  by_cases h1 : stepVal j ∣ t
  · have h1b : (t % stepVal j == 0) = true := hdvd.mpr h1
    simp only [h1, h1b, ↓reduceIte]
    set k := t / stepVal j
    by_cases hk : 0 < k
    · simp only [hk, ↓reduceIte]
      have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hS_pos : (0 : ℝ) < (S_CERT : ℝ) := by norm_num [S_CERT]
      have hB_pos : (0 : ℝ) < (B_SCALE : ℝ) := by norm_num [B_SCALE]
      rw [scale_int_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiv := int_ediv_le_real (dhVal j (divIdx (Nat.gcd (k * ga) 120)) * (B_SCALE : ℤ)) hk
      push_cast at hdiv
      nlinarith
    · simp [hk]
  · have h1b : (t % stepVal j == 0) = false := by
      cases hc : (t % stepVal j == 0)
      · rfl
      · exact absurd (hdvd.mp hc) h1
    simp [h1, h1b]

lemma evRealJ_le_evHiJ (ga t j : ℕ) :
    evRealJ ga t j ≤ (evHiJ ga t j : ℝ) / (SCALE_INT : ℝ) := by
  unfold evHiJ evRealJ
  have hdvd : (t % stepVal j == 0) = true ↔ stepVal j ∣ t := by
    rw [beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero]
  by_cases h1 : stepVal j ∣ t
  · have h1b : (t % stepVal j == 0) = true := hdvd.mpr h1
    simp only [h1, h1b, ↓reduceIte]
    set k := t / stepVal j
    by_cases hk : 0 < k
    · simp only [hk, ↓reduceIte]
      have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hS_pos : (0 : ℝ) < (S_CERT : ℝ) := by norm_num [S_CERT]
      have hB_pos : (0 : ℝ) < (B_SCALE : ℝ) := by norm_num [B_SCALE]
      rw [scale_int_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiv := real_le_int_cdiv (dhVal j (divIdx (Nat.gcd (k * ga) 120)) * (B_SCALE : ℤ)) hk
      push_cast at hdiv ⊢
      nlinarith
    · simp [hk]
  · have h1b : (t % stepVal j == 0) = false := by
      cases hc : (t % stepVal j == 0)
      · rfl
      · exact absurd (hdvd.mp hc) h1
    simp [h1, h1b]

lemma evRealJ_eq_zero_of_not_mem_jsAtSlot {ga q r j : ℕ} (hr : r < 420) (hj : j < 12)
    (hnot : j ∉ jsAtSlot r) : evRealJ ga (420 * q + r) j = 0 := by
  unfold evRealJ
  split_ifs with h1
  · exfalso
    have hcomp := checkSlotComplete_all r hr
    simp only [checkSlotComplete, Bool.and_eq_true] at hcomp
    have hj_ok := List.all_eq_true.mp hcomp.1 j (List.mem_range.mpr hj)
    have hg_dvd_r : Nat.gcd (stepVal j) 420 ∣ r := by
      have hg_s : Nat.gcd (stepVal j) 420 ∣ stepVal j := Nat.gcd_dvd_left _ _
      have hg_420 : Nat.gcd (stepVal j) 420 ∣ 420 := Nat.gcd_dvd_right _ _
      have hg_sum : Nat.gcd (stepVal j) 420 ∣ 420 * q + r := dvd_trans hg_s h1
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hg_420 q)).mp hg_sum
    have hmod : (r % Nat.gcd (stepVal j) 420 == 0) = true :=
      beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hg_dvd_r)
    rw [hmod] at hj_ok
    simp only [↓reduceIte, List.contains_iff_mem] at hj_ok
    exact hnot hj_ok
  · rfl

lemma evReal_eq_zero_of_not_mem_slots420 {ga q r : ℕ} (hr : r < 420)
    (hnot : r ∉ slots420) : evReal ga (420 * q + r) = 0 := by
  have hcomp := checkSlotComplete_all r hr
  simp only [checkSlotComplete, Bool.and_eq_true] at hcomp
  have hempty : (jsAtSlot r).isEmpty = true := by
    by_contra hne
    have hfalse : (jsAtSlot r).isEmpty = false := Bool.eq_false_iff.mpr hne
    have hmem := hcomp.2
    rw [hfalse] at hmem
    simp only [Bool.false_eq_true, ↓reduceIte, List.contains_iff_mem] at hmem
    exact hnot hmem
  have hnil : jsAtSlot r = [] := List.isEmpty_iff.mp hempty
  apply Finset.sum_eq_zero
  intro j hj
  apply evRealJ_eq_zero_of_not_mem_jsAtSlot hr (Finset.mem_range.mp hj)
  rw [hnil]
  simp

lemma sumEvLo_eq_sum_list (ga t : ℕ) (js : List ℕ) :
    (sumEvLo ga t js : ℝ) = (js.map (fun j ↦ (evLoJ ga t j : ℝ))).sum := by
  induction js with
  | nil => simp [sumEvLo]
  | cons j js ih => simp [sumEvLo, ih]

lemma sumEvHi_eq_sum_list (ga t : ℕ) (js : List ℕ) :
    (sumEvHi ga t js : ℝ) = (js.map (fun j ↦ (evHiJ ga t j : ℝ))).sum := by
  induction js with
  | nil => simp [sumEvHi]
  | cons j js ih => simp [sumEvHi, ih]

lemma sumEvLo_le_evReal {ga q r : ℕ} (hr_mem : r ∈ slots420) :
    (sumEvLo ga (420 * q + r) (jsAtSlot r) : ℝ) / (SCALE_INT : ℝ) ≤ evReal ga (420 * q + r) := by
  have hr_lt : r < 420 := slots420_lt_420 r hr_mem
  have hnodup : (jsAtSlot r).Nodup := jsAtSlot_nodup r
  have hlt12 : ∀ j ∈ jsAtSlot r, j < 12 := by
    have hall := List.all_eq_true.mp jsAtSlot_nodup_lt_ok r hr_mem
    intro j hj
    have := List.all_eq_true.mp hall j hj
    simpa [decide_eq_true_eq] using this
  have hsub : (jsAtSlot r).toFinset ⊆ Finset.range 12 := by
    intro j hj
    exact Finset.mem_range.mpr (hlt12 j (List.mem_toFinset.mp hj))
  have hreal_eq : evReal ga (420 * q + r) =
      ∑ j ∈ (jsAtSlot r).toFinset, evRealJ ga (420 * q + r) j := by
    symm
    apply Finset.sum_subset hsub
    intro j hj hnot
    exact evRealJ_eq_zero_of_not_mem_jsAtSlot hr_lt (Finset.mem_range.mp hj)
      (by simpa [List.mem_toFinset] using hnot)
  rw [hreal_eq, sumEvLo_eq_sum_list, ← List.sum_toFinset _ hnodup, Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  exact evLoJ_le_evRealJ ga (420 * q + r) j

lemma evReal_le_sumEvHi {ga q r : ℕ} (hr_mem : r ∈ slots420) :
    evReal ga (420 * q + r) ≤ (sumEvHi ga (420 * q + r) (jsAtSlot r) : ℝ) / (SCALE_INT : ℝ) := by
  have hr_lt : r < 420 := slots420_lt_420 r hr_mem
  have hnodup : (jsAtSlot r).Nodup := jsAtSlot_nodup r
  have hlt12 : ∀ j ∈ jsAtSlot r, j < 12 := by
    have hall := List.all_eq_true.mp jsAtSlot_nodup_lt_ok r hr_mem
    intro j hj
    have := List.all_eq_true.mp hall j hj
    simpa [decide_eq_true_eq] using this
  have hsub : (jsAtSlot r).toFinset ⊆ Finset.range 12 := by
    intro j hj
    exact Finset.mem_range.mpr (hlt12 j (List.mem_toFinset.mp hj))
  have hreal_eq : evReal ga (420 * q + r) =
      ∑ j ∈ (jsAtSlot r).toFinset, evRealJ ga (420 * q + r) j := by
    symm
    apply Finset.sum_subset hsub
    intro j hj hnot
    exact evRealJ_eq_zero_of_not_mem_jsAtSlot hr_lt (Finset.mem_range.mp hj)
      (by simpa [List.mem_toFinset] using hnot)
  rw [hreal_eq, sumEvHi_eq_sum_list, ← List.sum_toFinset _ hnodup, Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  exact evRealJ_le_evHiJ ga (420 * q + r) j

/-! ### Section 3: Exact single-`k` telescoping and bijection with `∑ t ∈ Icc 420 T, evReal` -/

lemma stepVal_mul_tNum {j : ℕ} (hj : j < 12) :
    stepVal j * tNum j = 420 * tDen j := by
  have h := List.all_eq_true.mp step_mul_eq j (List.mem_range.mpr hj)
  simpa [beq_iff_eq] using h

lemma stepVal_ge_420 {j : ℕ} (hj : j < 12) : 420 ≤ stepVal j := by
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [stepVal]

lemma tNum_pos {j : ℕ} (hj : j < 12) : 0 < tNum j := by
  by_cases h11 : j = 11
  · subst h11; simp [tNum]
  · have h := List.all_eq_true.mp t_strict_mono_ok j (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq] at h
    exact h.1

lemma tDen_pos {j : ℕ} (hj : j < 12) : 0 < tDen j := by
  by_cases h11 : j = 11
  · subst h11; simp [tDen]
  · have h := List.all_eq_true.mp t_strict_mono_ok j (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq] at h
    exact h.2.1

lemma t_mono {i j : ℕ} (hij : i ≤ j) (hj : j < 12) :
    tNum i * tDen j ≤ tNum j * tDen i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_refl _
  | succ j hij ih =>
    have hstep := List.all_eq_true.mp t_strict_mono_ok j (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq] at hstep
    have h1 := ih (by omega)
    have hdj : 0 < tDen j := hstep.2.1
    have hmul : tNum i * tDen (j + 1) * tDen j ≤ tNum (j + 1) * tDen i * tDen j := by
      calc tNum i * tDen (j + 1) * tDen j
          = (tNum i * tDen j) * tDen (j + 1) := by ring
        _ ≤ (tNum j * tDen i) * tDen (j + 1) := Nat.mul_le_mul_right _ h1
        _ = (tNum j * tDen (j + 1)) * tDen i := by ring
        _ ≤ (tNum (j + 1) * tDen j) * tDen i := Nat.mul_le_mul_right _ (le_of_lt hstep.2.2)
        _ = tNum (j + 1) * tDen i * tDen j := by ring
    exact Nat.le_of_mul_le_mul_right hmul hdj

lemma mul_stepVal_le_iff {n a k j : ℕ} (ha : 0 < a) (hj : j < 12) :
    k * stepVal j ≤ (420 * n) / a ↔ tDen j * (k * a) ≤ tNum j * n := by
  rw [Nat.le_div_iff_mul_le ha]
  have hp : 0 < tNum j := tNum_pos hj
  have hst : stepVal j * tNum j = 420 * tDen j := stepVal_mul_tNum hj
  constructor
  · intro h
    have h1 : k * stepVal j * a * tNum j ≤ 420 * n * tNum j := Nat.mul_le_mul_right _ h
    have h2 : 420 * (tDen j * (k * a)) ≤ 420 * (tNum j * n) := by
      have hl : 420 * (tDen j * (k * a)) = k * (stepVal j * tNum j) * a := by rw [hst]; ring
      have hr : 420 * (tNum j * n) = 420 * n * tNum j := by ring
      linarith
    omega
  · intro h
    have h1 : 420 * (tDen j * (k * a)) ≤ 420 * (tNum j * n) := Nat.mul_le_mul_left 420 h
    have h2 : (k * stepVal j * a) * tNum j ≤ (420 * n) * tNum j := by
      have hl : (k * stepVal j * a) * tNum j = 420 * (tDen j * (k * a)) := by
        calc (k * stepVal j * a) * tNum j = k * (stepVal j * tNum j) * a := by ring
          _ = k * (420 * tDen j) * a := by rw [hst]
          _ = 420 * (tDen j * (k * a)) := by ring
      have hr : (420 * n) * tNum j = 420 * (tNum j * n) := by ring
      linarith
    exact Nat.le_of_mul_le_mul_right h2 hp

lemma dhVal_eq {j e : ℕ} (hj : j < 11) (he : e < 16) :
    dhVal j e = (if j = 0 then 0 else (hVal (j - 1) e : ℤ)) - (hVal j e : ℤ) := by
  have h1 := List.all_eq_true.mp dhVal_eq_ok j (List.mem_range.mpr hj)
  have h2 := List.all_eq_true.mp h1 e (List.mem_range.mpr he)
  by_cases hj0 : j = 0
  · subst hj0; simpa [beq_iff_eq] using h2
  · have hjb : (j == 0) = false := beq_false_of_ne hj0
    simpa [hj0, hjb, beq_iff_eq] using h2

lemma dhVal_11 {e : ℕ} (he : e < 16) : dhVal 11 e = (hVal 10 e : ℤ) := by
  have h := List.all_eq_true.mp dhVal_11_ok e (List.mem_range.mpr he)
  simpa [beq_iff_eq] using h

/-- Abstract 12-term monotone telescoping identity used for each fixed multiple `k`. -/
lemma mono_telescope_12 (c : ℕ → Prop) [DecidablePred c]
    (hmono : ∀ j < 11, c j → c (j + 1)) (v : ℕ → ℝ) :
    (∑ j ∈ Finset.range 11, if ¬ c j ∧ c (j + 1) then v j else 0) =
      (if c 11 then v 10 else 0) +
      ∑ j ∈ Finset.range 11, if c j then (if j = 0 then 0 else v (j - 1)) - v j else 0 := by
  have hstep : ∀ m ≤ 11,
      (∑ j ∈ Finset.range m, if ¬ c j ∧ c (j + 1) then v j else 0) =
        (if c m then (if m = 0 then 0 else v (m - 1)) else 0) +
        ∑ j ∈ Finset.range m, if c j then (if j = 0 then 0 else v (j - 1)) - v j else 0 := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega)]
      by_cases hcm : c m
      · have hcm1 : c (m + 1) := hmono m (by omega) hcm
        simp only [hcm, hcm1, not_true_eq_false, false_and, ↓reduceIte, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, add_tsub_cancel_right]
        ring
      · by_cases hcm1 : c (m + 1)
        · simp only [hcm, hcm1, not_false_eq_true, and_self, ↓reduceIte, Nat.add_eq_zero_iff,
            one_ne_zero, and_false, add_tsub_cancel_right]
          ring
        · simp only [hcm, hcm1, not_false_eq_true, and_false, ↓reduceIte]
          ring
  simpa using hstep 11 (le_refl 11)

lemma single_k_telescope {n a k : ℕ} (ha : 0 < a) (hk : 0 < k) :
    (a : ℝ) * (if k * a ≤ n then w120 n (k * a) else 0) =
      ∑ j ∈ Finset.range 12,
        if k * stepVal j ≤ (420 * n) / a then
          (dhVal j (divIdx (Nat.gcd (k * Nat.gcd a 120) 120)) : ℝ) / ((S_CERT : ℝ) * (k : ℝ))
        else 0 := by
  set T := (420 * n) / a
  set e := divIdx (Nat.gcd (k * Nat.gcd a 120) 120)
  have he : e < 16 := divIdx_lt_16 _
  have hgcd : divIdx (Nat.gcd (k * a) 120) = e := by rw [gcd_mul_120]
  have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hka_iff : k * a ≤ n ↔ k * stepVal 11 ≤ T := by
    have h11 := mul_stepVal_le_iff (n := n) (a := a) (k := k) (j := 11) ha (by omega)
    simpa [tNum, tDen] using h11.symm
  have hmono : ∀ j < 11, k * stepVal j ≤ T → k * stepVal (j + 1) ≤ T := by
    intro j hj hle
    have hanti := List.all_eq_true.mp step_strict_anti_ok j (List.mem_range.mpr hj)
    simp only [decide_eq_true_eq] at hanti
    exact le_trans (Nat.mul_le_mul_left k (le_of_lt hanti)) hle
  let v : ℕ → ℝ := fun j ↦ (hVal j e : ℝ) / ((S_CERT : ℝ) * (k : ℝ))
  have hlhs : (a : ℝ) * (if k * a ≤ n then w120 n (k * a) else 0) =
      ∑ j ∈ Finset.range 11, if ¬ (k * stepVal j ≤ T) ∧ k * stepVal (j + 1) ≤ T then v j else 0 := by
    by_cases hka : k * a ≤ n
    · simp only [hka, ↓reduceIte, w120, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj11 : j < 11 := Finset.mem_range.mp hj
      have hc1 : tNum j * n < tDen j * (k * a) ↔ ¬ (k * stepVal j ≤ T) := by
        rw [mul_stepVal_le_iff ha (by omega)]; omega
      have hc2 : tDen (j + 1) * (k * a) ≤ tNum (j + 1) * n ↔ k * stepVal (j + 1) ≤ T :=
        (mul_stepVal_le_iff ha (by omega)).symm
      simp only [hc1, hc2, hgcd]
      split_ifs
      · simp only [v, Nat.cast_mul]; field_simp
      · ring
    · simp only [hka, ↓reduceIte, mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      have hj11 : j < 11 := Finset.mem_range.mp hj
      have hnot11 : ¬ (k * stepVal 11 ≤ T) := mt hka_iff.mpr hka
      have hnotj1 : ¬ (k * stepVal (j + 1) ≤ T) := by
        intro hle
        have : k * stepVal 11 ≤ T := by
          have hstep_le : stepVal 11 ≤ stepVal (j + 1) := by
            have := stepVal_ge_420 (j := j + 1) (by omega)
            simpa [stepVal] using this
          exact le_trans (Nat.mul_le_mul_left k hstep_le) hle
        exact hnot11 this
      simp [hnotj1]
  rw [hlhs, mono_telescope_12 (fun j ↦ k * stepVal j ≤ T) hmono v]
  conv_rhs => rw [Finset.sum_range_succ]
  rw [add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hj11 : j < 11 := Finset.mem_range.mp hj
    rw [dhVal_eq hj11 he]
    split_ifs with hc hj0
    · simp only [v, hj0, Int.cast_sub, Int.cast_zero, Int.cast_natCast]; ring
    · simp only [v, Int.cast_sub, Int.cast_natCast]; ring
    · rfl
  · rw [dhVal_11 he]
    simp only [v, Int.cast_natCast]

lemma mul_sum_multiples_eq_sum_evReal {n a : ℕ} (ha : 1 ≤ a) (_han : a ≤ n) :
    (a : ℝ) * ∑ m ∈ multiples n a, w120 n m =
      ∑ t ∈ Finset.Icc 420 ((420 * n) / a), evReal (Nat.gcd a 120) t := by
  set q := n / a
  set T := (420 * n) / a
  set ga := Nat.gcd a 120
  have ha0 : 0 < a := by omega
  have hmult_img : multiples n a = (Finset.Icc 1 q).image (fun k ↦ k * a) := by
    ext m
    simp only [multiples, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hm1, hmn⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, ?_⟩, mul_comm k a⟩
      · by_contra hk0
        have : k = 0 := by omega
        subst this; simp at hm1
      · exact (Nat.le_div_iff_mul_le ha0).mpr (by linarith)
    · rintro ⟨k, ⟨hk1, hkq⟩, rfl⟩
      have hka_le : k * a ≤ n := (Nat.le_div_iff_mul_le ha0).mp hkq
      exact ⟨⟨by nlinarith, hka_le⟩, ⟨k, mul_comm k a⟩⟩
  rw [hmult_img, Finset.sum_image (fun x _ y _ hxy ↦ Nat.eq_of_mul_eq_mul_right ha0 hxy),
    Finset.mul_sum]
  have hrew : ∑ k ∈ Finset.Icc 1 q, (a : ℝ) * w120 n (k * a) =
      ∑ k ∈ Finset.Icc 1 q, ∑ j ∈ Finset.range 12,
        if k * stepVal j ≤ T then
          (dhVal j (divIdx (Nat.gcd (k * ga) 120)) : ℝ) / ((S_CERT : ℝ) * (k : ℝ))
        else 0 := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk_icc := Finset.mem_Icc.mp hk
    have hka : k * a ≤ n := (Nat.le_div_iff_mul_le ha0).mp hk_icc.2
    have htel := single_k_telescope (n := n) (a := a) (k := k) ha0 (by omega)
    simpa [hka, T, ga] using htel
  rw [hrew, Finset.sum_comm]
  unfold evReal
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hj12 : j < 12 := Finset.mem_range.mp hj
  have hst_ge : 420 ≤ stepVal j := stepVal_ge_420 hj12
  have hst_pos : 0 < stepVal j := by omega
  rw [← Finset.sum_filter]
  have hfilt_t : ∑ t ∈ Finset.Icc 420 T, evRealJ ga t j =
      ∑ t ∈ (Finset.Icc 420 T).filter (fun t ↦ stepVal j ∣ t),
        (dhVal j (divIdx (Nat.gcd ((t / stepVal j) * ga) 120)) : ℝ) /
          ((S_CERT : ℝ) * ((t / stepVal j : ℕ) : ℝ)) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t ht
    have ht_ge : 420 ≤ t := (Finset.mem_Icc.mp ht).1
    unfold evRealJ
    by_cases hdvd : stepVal j ∣ t
    · have hle : stepVal j ≤ t := Nat.le_of_dvd (by omega) hdvd
      have hk0 : 0 < t / stepVal j := Nat.div_pos hle hst_pos
      simp [hdvd, hk0]
    · simp [hdvd]
  rw [hfilt_t]
  symm
  apply Finset.sum_nbij (fun t ↦ t / stepVal j)
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_Icc] at ht ⊢
    have hle_t : stepVal j ≤ t := Nat.le_of_dvd (by omega) ht.2
    have hk_pos : 1 ≤ t / stepVal j := Nat.div_pos hle_t hst_pos
    have hmul : (t / stepVal j) * stepVal j = t := Nat.div_mul_cancel ht.2
    have hmul_le_T : (t / stepVal j) * stepVal j ≤ T := by rw [hmul]; exact ht.1.2
    have hk_le_q : t / stepVal j ≤ q := by
      have h420 : (t / stepVal j) * 420 ≤ T :=
        le_trans (Nat.mul_le_mul_left _ hst_ge) hmul_le_T
      have h420a : (t / stepVal j) * 420 * a ≤ 420 * n := (Nat.le_div_iff_mul_le ha0).mp h420
      exact (Nat.le_div_iff_mul_le ha0).mpr (by nlinarith)
    exact ⟨⟨hk_pos, hk_le_q⟩, hmul_le_T⟩
  · intro t1 ht1 t2 ht2 heq
    dsimp at heq
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ht1)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp ht2)).2
    calc t1 = (t1 / stepVal j) * stepVal j := (Nat.div_mul_cancel h1).symm
      _ = (t2 / stepVal j) * stepVal j := by rw [heq]
      _ = t2 := Nat.div_mul_cancel h2
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk
    refine ⟨k * stepVal j, ?_, Nat.mul_div_cancel k hst_pos⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    have hge420 : 420 ≤ k * stepVal j := by nlinarith [hk.1.1, hst_ge]
    exact ⟨⟨hge420, hk.2⟩, dvd_mul_left (stepVal j) k⟩
  · intro t _; rfl

/-! ### Section 4: Sweep-line soundness (`runSweepLo_sound` and `runSweepBoth_sound`) -/

lemma sum_Icc_eq_of_zero_above {f : ℕ → ℝ} {a b c : ℕ} (_hab : a ≤ b + 1) (hbc : b ≤ c)
    (hz : ∀ u, b < u → u ≤ c → f u = 0) :
    ∑ u ∈ Finset.Icc a c, f u = ∑ u ∈ Finset.Icc a b, f u := by
  symm
  apply Finset.sum_subset
  · intro u hu; rw [Finset.mem_Icc] at hu ⊢; omega
  · intro u hu hnot
    rw [Finset.mem_Icc] at hu hnot
    exact hz u (by omega) hu.2

lemma sum_Icc_succ_of_le {f : ℕ → ℝ} {a t : ℕ} (hat : a ≤ t) (ht1 : 1 ≤ t) :
    ∑ u ∈ Finset.Icc a t, f u = (∑ u ∈ Finset.Icc a (t - 1), f u) + f t := by
  have ht : t = (t - 1) + 1 := by omega
  conv_lhs => rw [ht]
  rw [Finset.sum_Icc_succ_top (by omega)]
  rw [← ht]

lemma stepSlotsLo_sound (ga q : ℕ) (hq : 1 ≤ q) :
    ∀ (rs : List ℕ) (hi : ℕ) (acc acc' : ℤ),
      rs.Pairwise (· < ·) →
      (∀ r ∈ rs, r ∈ slots420) →
      419 ≤ hi →
      hi < 420 * q + 420 →
      (∀ r ∈ rs, hi < 420 * q + r) →
      (∀ u, hi < u → u < 420 * q + 420 → (∀ r ∈ rs, u ≠ 420 * q + r) → evReal ga u = 0) →
      (acc : ℝ) / (SCALE_INT : ℝ) ≤ ∑ u ∈ Finset.Icc 420 hi, evReal ga u →
      stepSlotsLo ga q rs acc = some acc' →
      ((acc' : ℝ) / (SCALE_INT : ℝ) ≤ ∑ u ∈ Finset.Icc 420 (420 * q + 419), evReal ga u ∧
        (∀ T, (∃ r ∈ rs, 420 * q + r ≤ T) → T ≤ 420 * q + 419 →
          1 ≤ ∑ u ∈ Finset.Icc 420 T, evReal ga u)) := by
  intro rs
  induction rs with
  | nil =>
    intro hi acc acc' _ _ hhi_lo hhi_lt _ hzero hacc hstep
    simp only [stepSlotsLo, Option.some.injEq] at hstep
    subst hstep
    refine ⟨?_, ?_⟩
    · rw [sum_Icc_eq_of_zero_above (by omega) (by omega) (fun u h1 h2 ↦ hzero u h1 (by omega) (by simp))]
      exact hacc
    · intro T ⟨r, hr, _⟩ _; simp at hr
  | cons r rs ih =>
    intro hi acc acc' hpw hmem hhi_lo hhi_lt hlt_rs hzero hacc hstep
    simp only [stepSlotsLo] at hstep
    set t := 420 * q + r
    set acc1 := acc + sumEvLo ga t (jsAtSlot r)
    have hge_step : SCALE_INT ≤ acc1 ∧ stepSlotsLo ga q rs acc1 = some acc' := by
      by_cases hge : SCALE_INT ≤ acc1
      · simp only [hge, ↓reduceIte] at hstep; exact ⟨hge, hstep⟩
      · simp [hge] at hstep
    rcases hge_step with ⟨hge, hstep⟩
    have hr_mem : r ∈ slots420 := hmem r (by simp)
    have hr_lt : r < 420 := slots420_lt_420 r hr_mem
    have hhi_lt_t : hi < t := hlt_rs r (by simp)
    have hpw_cons := List.pairwise_cons.mp hpw
    have hsum_t_minus : ∑ u ∈ Finset.Icc 420 (t - 1), evReal ga u =
        ∑ u ∈ Finset.Icc 420 hi, evReal ga u := by
      apply sum_Icc_eq_of_zero_above (by omega) (by omega)
      intro u h1 h2
      apply hzero u h1 (by omega)
      intro r' hr'
      rcases List.mem_cons.mp hr' with rfl | hr'_tl
      · omega
      · have : r < r' := hpw_cons.1 r' hr'_tl
        omega
    have hsum_t : (acc1 : ℝ) / (SCALE_INT : ℝ) ≤ ∑ u ∈ Finset.Icc 420 t, evReal ga u := by
      rw [sum_Icc_succ_of_le (by omega) (by omega), hsum_t_minus]
      have hadd : (acc1 : ℝ) / (SCALE_INT : ℝ) =
          (acc : ℝ) / (SCALE_INT : ℝ) + (sumEvLo ga t (jsAtSlot r) : ℝ) / (SCALE_INT : ℝ) := by
        simp only [acc1, Int.cast_add, add_div]
      rw [hadd]
      exact add_le_add hacc (sumEvLo_le_evReal hr_mem)
    have h1_le_t : (1 : ℝ) ≤ ∑ u ∈ Finset.Icc 420 t, evReal ga u := by
      have hsc_pos : (0 : ℝ) < (SCALE_INT : ℝ) := by norm_num [SCALE_INT]
      have hle1 : (1 : ℝ) ≤ (acc1 : ℝ) / (SCALE_INT : ℝ) := by
        rw [one_le_div hsc_pos]
        exact_mod_cast hge
      linarith
    have hrec := ih t acc1 acc' hpw_cons.2 (fun r' hr' ↦ hmem r' (List.mem_cons_of_mem r hr'))
      (by omega) (by omega)
      (fun r' hr' ↦ by have := hpw_cons.1 r' hr'; omega)
      (fun u h1 h2 hne ↦ hzero u (by omega) h2 (fun r' hr' ↦ by
        rcases List.mem_cons.mp hr' with rfl | hr'_tl
        · omega
        · exact hne r' hr'_tl))
      hsum_t hstep
    refine ⟨hrec.1, ?_⟩
    intro T hT_ex hT_hi
    by_cases htl : ∃ r' ∈ rs, 420 * q + r' ≤ T
    · exact hrec.2 T htl hT_hi
    · have ht_le_T : t ≤ T := by
        rcases hT_ex with ⟨r', hr', hle⟩
        rcases List.mem_cons.mp hr' with rfl | hr'_tl
        · exact hle
        · exact absurd ⟨r', hr'_tl, hle⟩ htl
      have hsum_eq : ∑ u ∈ Finset.Icc 420 T, evReal ga u =
          ∑ u ∈ Finset.Icc 420 t, evReal ga u := by
        apply sum_Icc_eq_of_zero_above (by omega) ht_le_T
        intro u h1 h2
        apply hzero u (by omega) (by omega)
        intro r' hr'
        rcases List.mem_cons.mp hr' with rfl | hr'_tl
        · omega
        · intro heq
          exact htl ⟨r', hr'_tl, by omega⟩
      rw [hsum_eq]
      exact h1_le_t

lemma runSweepLo_sound (ga : ℕ) :
    ∀ (n q : ℕ) (acc accFinal : ℤ),
      1 ≤ q →
      (acc : ℝ) / (SCALE_INT : ℝ) ≤ ∑ u ∈ Finset.Icc 420 (420 * q - 1), evReal ga u →
      runSweepLo ga q n acc = some accFinal →
      ∀ T, 420 * q ≤ T → T ≤ 420 * (q + n) - 1 →
        1 ≤ ∑ u ∈ Finset.Icc 420 T, evReal ga u := by
  intro n
  induction n with
  | zero => intro q _ _ _ _ _ T h1 h2; omega
  | succ n ih =>
    intro q acc accFinal hq hacc hrun T hT_lo hT_hi
    simp only [runSweepLo] at hrun
    cases hs : stepSlotsLo ga q slots420 acc with
    | none => simp [hs] at hrun
    | some acc' =>
      simp only [hs] at hrun
      have hstep := stepSlotsLo_sound ga q hq slots420 (420 * q - 1) acc acc'
        slots420_strict_mono (fun _ h ↦ h) (by omega) (by omega)
        (fun r _ ↦ by omega)
        (fun u h1 h2 hne ↦ by
          have hr_lt : u - 420 * q < 420 := by omega
          have hu_eq : u = 420 * q + (u - 420 * q) := by omega
          rw [hu_eq]
          exact evReal_eq_zero_of_not_mem_slots420 hr_lt (fun hmem ↦ hne _ hmem hu_eq))
        hacc hs
      by_cases hT_cur : T ≤ 420 * q + 419
      · exact hstep.2 T ⟨0, by decide, by omega⟩ hT_cur
      · have hacc' : (acc' : ℝ) / (SCALE_INT : ℝ) ≤
            ∑ u ∈ Finset.Icc 420 (420 * (q + 1) - 1), evReal ga u := by
          have : 420 * (q + 1) - 1 = 420 * q + 419 := by omega
          rw [this]; exact hstep.1
        exact ih (q + 1) acc' accFinal (by omega) hacc' hrun T (by omega) (by omega)

lemma stepSlotsBoth_sound (q : ℕ) (hq : 1 ≤ q) :
    ∀ (rs : List ℕ) (hi : ℕ) (accLo accHi accLo' accHi' : ℤ),
      rs.Pairwise (· < ·) →
      (∀ r ∈ rs, r ∈ slots420) →
      419 ≤ hi →
      hi < 420 * q + 420 →
      (∀ r ∈ rs, hi < 420 * q + r) →
      (∀ u, hi < u → u < 420 * q + 420 → (∀ r ∈ rs, u ≠ 420 * q + r) → evReal 1 u = 0) →
      (accLo : ℝ) / (SCALE_INT : ℝ) ≤ ∑ u ∈ Finset.Icc 420 hi, evReal 1 u →
      ∑ u ∈ Finset.Icc 420 hi, evReal 1 u ≤ (accHi : ℝ) / (SCALE_INT : ℝ) →
      stepSlotsBoth q rs accLo accHi = some (accLo', accHi') →
      ((accLo' : ℝ) / (SCALE_INT : ℝ) ≤ ∑ u ∈ Finset.Icc 420 (420 * q + 419), evReal 1 u ∧
        ∑ u ∈ Finset.Icc 420 (420 * q + 419), evReal 1 u ≤ (accHi' : ℝ) / (SCALE_INT : ℝ) ∧
        (∀ T, (∃ r ∈ rs, 420 * q + r ≤ T) → T ≤ 420 * q + 419 →
          1 ≤ ∑ u ∈ Finset.Icc 420 T, evReal 1 u) ∧
        (0 ∈ rs → 201 ≤ q → q ≤ 6717 →
          ∑ u ∈ Finset.Icc 420 (420 * q), evReal 1 u < 4699 / 4620)) := by
  intro rs
  induction rs with
  | nil =>
    intro hi accLo accHi accLo' accHi' _ _ hhi_lo hhi_lt _ hzero hlo hhi hstep
    simp only [stepSlotsBoth, Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl, rfl⟩
    have hsum_eq : ∑ u ∈ Finset.Icc 420 (420 * q + 419), evReal 1 u =
        ∑ u ∈ Finset.Icc 420 hi, evReal 1 u :=
      sum_Icc_eq_of_zero_above (by omega) (by omega) (fun u h1 h2 ↦ hzero u h1 (by omega) (by simp))
    rw [hsum_eq]
    exact ⟨hlo, hhi, fun _ ⟨r, hr, _⟩ _ ↦ by simp at hr, fun h0 _ _ ↦ by simp at h0⟩
  | cons r rs ih =>
    intro hi accLo accHi accLo' accHi' hpw hmem hhi_lo hhi_lt hlt_rs hzero hlo hhi hstep
    simp only [stepSlotsBoth] at hstep
    set t := 420 * q + r
    set accLo1 := accLo + sumEvLo 1 t (jsAtSlot r)
    set accHi1 := accHi + sumEvHi 1 t (jsAtSlot r)
    have hok_step : (decide (SCALE_INT ≤ accLo1) &&
        (if r == 0 && decide (201 ≤ q ∧ q ≤ 6717) then decide (accHi1 * 4620 < 4699 * SCALE_INT)
         else if r == 0 then decide (SCALE_INT ≤ accHi1) else true)) = true ∧
        stepSlotsBoth q rs accLo1 accHi1 = some (accLo', accHi') := by
      cases hcond : (decide (SCALE_INT ≤ accLo1) &&
        (if r == 0 && decide (201 ≤ q ∧ q ≤ 6717) then decide (accHi1 * 4620 < 4699 * SCALE_INT)
         else if r == 0 then decide (SCALE_INT ≤ accHi1) else true))
      · rw [hcond] at hstep; simp at hstep
      · rw [hcond] at hstep; exact ⟨rfl, hstep⟩
    rcases hok_step with ⟨hok, hstep⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    have hr_mem : r ∈ slots420 := hmem r (by simp)
    have hr_lt : r < 420 := slots420_lt_420 r hr_mem
    have hhi_lt_t : hi < t := hlt_rs r (by simp)
    have hpw_cons := List.pairwise_cons.mp hpw
    have hsum_t_minus : ∑ u ∈ Finset.Icc 420 (t - 1), evReal 1 u =
        ∑ u ∈ Finset.Icc 420 hi, evReal 1 u := by
      apply sum_Icc_eq_of_zero_above (by omega) (by omega)
      intro u h1 h2
      apply hzero u h1 (by omega)
      intro r' hr'
      rcases List.mem_cons.mp hr' with rfl | hr'_tl
      · omega
      · have := hpw_cons.1 r' hr'_tl; omega
    have hsum_t_lo : (accLo1 : ℝ) / (SCALE_INT : ℝ) ≤ ∑ u ∈ Finset.Icc 420 t, evReal 1 u := by
      rw [sum_Icc_succ_of_le (by omega) (by omega), hsum_t_minus]
      have hadd : (accLo1 : ℝ) / (SCALE_INT : ℝ) =
          (accLo : ℝ) / (SCALE_INT : ℝ) + (sumEvLo 1 t (jsAtSlot r) : ℝ) / (SCALE_INT : ℝ) := by
        simp only [accLo1, Int.cast_add, add_div]
      rw [hadd]
      exact add_le_add hlo (sumEvLo_le_evReal hr_mem)
    have hsum_t_hi : ∑ u ∈ Finset.Icc 420 t, evReal 1 u ≤ (accHi1 : ℝ) / (SCALE_INT : ℝ) := by
      rw [sum_Icc_succ_of_le (by omega) (by omega), hsum_t_minus]
      have hadd : (accHi1 : ℝ) / (SCALE_INT : ℝ) =
          (accHi : ℝ) / (SCALE_INT : ℝ) + (sumEvHi 1 t (jsAtSlot r) : ℝ) / (SCALE_INT : ℝ) := by
        simp only [accHi1, Int.cast_add, add_div]
      rw [hadd]
      exact add_le_add hhi (evReal_le_sumEvHi hr_mem)
    have hsc_pos : (0 : ℝ) < (SCALE_INT : ℝ) := by norm_num [SCALE_INT]
    have h1_le_t : (1 : ℝ) ≤ ∑ u ∈ Finset.Icc 420 t, evReal 1 u := by
      have hle1 : (1 : ℝ) ≤ (accLo1 : ℝ) / (SCALE_INT : ℝ) := by
        rw [one_le_div hsc_pos]; exact_mod_cast hok.1
      linarith
    have hrec := ih t accLo1 accHi1 accLo' accHi' hpw_cons.2
      (fun r' hr' ↦ hmem r' (List.mem_cons_of_mem r hr')) (by omega) (by omega)
      (fun r' hr' ↦ by have := hpw_cons.1 r' hr'; omega)
      (fun u h1 h2 hne ↦ hzero u (by omega) h2 (fun r' hr' ↦ by
        rcases List.mem_cons.mp hr' with rfl | hr'_tl
        · omega
        · exact hne r' hr'_tl))
      hsum_t_lo hsum_t_hi hstep
    refine ⟨hrec.1, hrec.2.1, ?_, ?_⟩
    · intro T hT_ex hT_hi
      by_cases htl : ∃ r' ∈ rs, 420 * q + r' ≤ T
      · exact hrec.2.2.1 T htl hT_hi
      · have ht_le_T : t ≤ T := by
          rcases hT_ex with ⟨r', hr', hle⟩
          rcases List.mem_cons.mp hr' with rfl | hr'_tl
          · exact hle
          · exact absurd ⟨r', hr'_tl, hle⟩ htl
        have hsum_eq : ∑ u ∈ Finset.Icc 420 T, evReal 1 u =
            ∑ u ∈ Finset.Icc 420 t, evReal 1 u := by
          apply sum_Icc_eq_of_zero_above (by omega) ht_le_T
          intro u h1 h2
          apply hzero u (by omega) (by omega)
          intro r' hr'
          rcases List.mem_cons.mp hr' with rfl | hr'_tl
          · omega
          · intro heq; exact htl ⟨r', hr'_tl, by omega⟩
        rw [hsum_eq]; exact h1_le_t
    · intro h0 hq1 hq2
      rcases List.mem_cons.mp h0 with hreq | h0_tl
      · subst hreq
        have hok2 := hok.2
        simp only [beq_self_eq_true, hq1, hq2, and_self,
          ↓reduceIte, decide_eq_true_eq] at hok2
        have hlt_r : ((accHi1 : ℝ) * 4620) < 4699 * (SCALE_INT : ℝ) := by exact_mod_cast hok2
        have hdiv : (accHi1 : ℝ) / (SCALE_INT : ℝ) < 4699 / 4620 := by
          rw [div_lt_div_iff₀ hsc_pos (by norm_num)]
          linarith
        have ht0 : t = 420 * q := by omega
        rw [ht0] at hsum_t_hi
        linarith
      · exact hrec.2.2.2 h0_tl hq1 hq2

lemma runSweepBoth_sound :
    ∀ (n q : ℕ) (accLo accHi loFinal hiFinal : ℤ),
      1 ≤ q →
      (accLo : ℝ) / (SCALE_INT : ℝ) ≤ ∑ u ∈ Finset.Icc 420 (420 * q - 1), evReal 1 u →
      ∑ u ∈ Finset.Icc 420 (420 * q - 1), evReal 1 u ≤ (accHi : ℝ) / (SCALE_INT : ℝ) →
      runSweepBoth q n accLo accHi = some (loFinal, hiFinal) →
      ((∀ T, 420 * q ≤ T → T ≤ 420 * (q + n) - 1 →
          1 ≤ ∑ u ∈ Finset.Icc 420 T, evReal 1 u) ∧
       (∀ m, q ≤ m → m < q + n → 201 ≤ m → m ≤ 6717 →
          ∑ u ∈ Finset.Icc 420 (420 * m), evReal 1 u < 4699 / 4620)) := by
  intro n
  induction n with
  | zero =>
    intro q _ _ _ _ _ _ _ _
    exact ⟨fun _ h1 h2 ↦ by omega, fun _ h1 h2 _ _ ↦ by omega⟩
  | succ n ih =>
    intro q accLo accHi loFinal hiFinal hq hlo hhi hrun
    simp only [runSweepBoth] at hrun
    cases hs : stepSlotsBoth q slots420 accLo accHi with
    | none => simp [hs] at hrun
    | some p =>
      rcases p with ⟨accLo', accHi'⟩
      simp only [hs] at hrun
      have hstep := stepSlotsBoth_sound q hq slots420 (420 * q - 1) accLo accHi accLo' accHi'
        slots420_strict_mono (fun _ h ↦ h) (by omega) (by omega)
        (fun r _ ↦ by omega)
        (fun u h1 h2 hne ↦ by
          have hr_lt : u - 420 * q < 420 := by omega
          have hu_eq : u = 420 * q + (u - 420 * q) := by omega
          rw [hu_eq]
          exact evReal_eq_zero_of_not_mem_slots420 hr_lt (fun hmem ↦ hne _ hmem hu_eq))
        hlo hhi hs
      have hlo' : (accLo' : ℝ) / (SCALE_INT : ℝ) ≤
          ∑ u ∈ Finset.Icc 420 (420 * (q + 1) - 1), evReal 1 u := by
        have : 420 * (q + 1) - 1 = 420 * q + 419 := by omega
        rw [this]; exact hstep.1
      have hhi' : ∑ u ∈ Finset.Icc 420 (420 * (q + 1) - 1), evReal 1 u ≤
          (accHi' : ℝ) / (SCALE_INT : ℝ) := by
        have : 420 * (q + 1) - 1 = 420 * q + 419 := by omega
        rw [this]; exact hstep.2.1
      have hrec := ih (q + 1) accLo' accHi' loFinal hiFinal (by omega) hlo' hhi' hrun
      refine ⟨?_, ?_⟩
      · intro T hT_lo hT_hi
        by_cases hT_cur : T ≤ 420 * q + 419
        · exact hstep.2.2.1 T ⟨0, by decide, by omega⟩ hT_cur
        · exact hrec.1 T (by omega) (by omega)
      · intro m hm1 hm2 hm201 hm6717
        by_cases hmq : m = q
        · subst hmq
          exact hstep.2.2.2 (by decide) hm201 hm6717
        · exact hrec.2 m (by omega) (by omega) hm201 hm6717

/-- Coverage for all `a ∈ [1, n]` with `n / a ≤ qPlain (divIdx (gcd a 120))`. -/
lemma cov_small_q {n a : ℕ} (ha1 : 1 ≤ a) (han : a ≤ n)
    (hq : n / a ≤ qPlain (divIdx (Nat.gcd a 120))) :
    (1 : ℝ) / a ≤ ∑ m ∈ multiples n a, w120 n m := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ ha_pos, mul_comm, mul_sum_multiples_eq_sum_evReal ha1 han]
  set ga := Nat.gcd a 120
  set T := (420 * n) / a
  have hT_lo : 420 ≤ T := by
    rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith
  have hT_hi : T ≤ 420 * (qPlain (divIdx ga) + 1) - 1 := by
    have hna : n < (qPlain (divIdx ga) + 1) * a := by
      have := Nat.lt_div_mul_add (a := n) (b := a) (by omega)
      nlinarith
    have h420 : 420 * n < 420 * (qPlain (divIdx ga) + 1) * a := by nlinarith
    have hdiv_lt : (420 * n) / a < 420 * (qPlain (divIdx ga) + 1) :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr h420
    omega
  have hga_dvd : ga ∣ 120 := Nat.gcd_dvd_right a 120
  have hga_pos : 0 < ga := gcd_120_pos a
  have hga_val : ga = divVal (divIdx ga) := (divVal_divIdx_of_dvd hga_pos hga_dvd).symm
  have hi_lt : divIdx ga < 16 := divIdx_lt_16 ga
  have hi_cases : divIdx ga = 0 ∨ divIdx ga = 1 ∨ divIdx ga = 2 ∨ divIdx ga = 3 ∨
      divIdx ga = 4 ∨ divIdx ga = 5 ∨ divIdx ga = 6 ∨ divIdx ga = 7 ∨
      divIdx ga = 8 ∨ divIdx ga = 9 ∨ divIdx ga = 10 ∨ divIdx ga = 11 ∨
      divIdx ga = 12 ∨ divIdx ga = 13 ∨ divIdx ga = 14 ∨ divIdx ga = 15 := by omega
  have hbase_lo : ∀ g, ((0 : ℤ) : ℝ) / (SCALE_INT : ℝ) ≤
      ∑ u ∈ Finset.Icc 420 (420 * 1 - 1), evReal g u := by intro g; simp
  have hbase_hi : ∑ u ∈ Finset.Icc 420 (420 * 1 - 1), evReal 1 u ≤
      ((0 : ℤ) : ℝ) / (SCALE_INT : ℝ) := by simp
  rcases hi_cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have hga1 : ga = 1 := by rw [hga_val, h]; rfl
    rw [hga1]
    have hQ : qPlain (divIdx ga) = 12896 := by rw [h]; rfl
    rw [hQ] at hT_hi
    exact (runSweepBoth_sound 12896 1 0 0 _ _ le_rfl (hbase_lo 1) hbase_hi sweep1_all_ok).1 T hT_lo hT_hi
  · have hga2 : ga = 2 := by rw [hga_val, h]; rfl
    rw [hga2]; have hQ : qPlain (divIdx ga) = 312 := by rw [h]; rfl
    rw [hQ] at hT_hi
    exact runSweepLo_sound 2 312 1 0 _ le_rfl (hbase_lo 2) sweep_g2_ok T hT_lo hT_hi
  · have hga3 : ga = 3 := by rw [hga_val, h]; rfl
    rw [hga3]; have hQ : qPlain (divIdx ga) = 760 := by rw [h]; rfl
    rw [hQ] at hT_hi
    exact runSweepLo_sound 3 760 1 0 _ le_rfl (hbase_lo 3) sweep_g3_ok T hT_lo hT_hi
  · have hga4 : ga = 4 := by rw [hga_val, h]; rfl
    rw [hga4]; have hQ : qPlain (divIdx ga) = 339 := by rw [h]; rfl
    rw [hQ] at hT_hi
    exact runSweepLo_sound 4 339 1 0 _ le_rfl (hbase_lo 4) sweep_g4_ok T hT_lo hT_hi
  · have hga5 : ga = 5 := by rw [hga_val, h]; rfl
    rw [hga5]; have hQ : qPlain (divIdx ga) = 839 := by rw [h]; rfl
    rw [hQ] at hT_hi
    exact runSweepLo_sound 5 839 1 0 _ le_rfl (hbase_lo 5) sweep_g5_ok T hT_lo hT_hi
  · have hga6 : ga = 6 := by rw [hga_val, h]; rfl
    rw [hga6]; have hQ : qPlain (divIdx ga) = 225 := by rw [h]; rfl
    rw [hQ] at hT_hi
    exact runSweepLo_sound 6 225 1 0 _ le_rfl (hbase_lo 6) sweep_g6_ok T hT_lo hT_hi
  · have hga8 : ga = 8 := by rw [hga_val, h]; rfl
    rw [hga8]; have hQ : qPlain (divIdx ga) = 398 := by rw [h]; rfl
    rw [hQ] at hT_hi
    exact runSweepLo_sound 8 398 1 0 _ le_rfl (hbase_lo 8) sweep_g8_ok T hT_lo hT_hi
  · have hga10 : ga = 10 := by rw [hga_val, h]; rfl
    rw [hga10]; have hQ : qPlain (divIdx ga) = 199 := by rw [h]; rfl
    rw [hQ] at hT_hi
    exact runSweepLo_sound 10 199 1 0 _ le_rfl (hbase_lo 10) sweep_g10_ok T hT_lo hT_hi
  · have hga12 : ga = 12 := by rw [hga_val, h]; rfl
    rw [hga12]; have hQ : qPlain (divIdx ga) = 287 := by rw [h]; rfl
    rw [hQ] at hT_hi
    exact runSweepLo_sound 12 287 1 0 _ le_rfl (hbase_lo 12) sweep_g12_ok T hT_lo hT_hi
  · have hga15 : ga = 15 := by rw [hga_val, h]; rfl
    rw [hga15]; have hQ : qPlain (divIdx ga) = 384 := by rw [h]; rfl
    rw [hQ] at hT_hi
    exact runSweepLo_sound 15 384 1 0 _ le_rfl (hbase_lo 15) sweep_g15_ok T hT_lo hT_hi
  · have hga20 : ga = 20 := by rw [hga_val, h]; rfl
    rw [hga20]; have hQ : qPlain (divIdx ga) = 230 := by rw [h]; rfl
    rw [hQ] at hT_hi
    exact runSweepLo_sound 20 230 1 0 _ le_rfl (hbase_lo 20) sweep_g20_ok T hT_lo hT_hi
  · have hga24 : ga = 24 := by rw [hga_val, h]; rfl
    rw [hga24]; have hQ : qPlain (divIdx ga) = 407 := by rw [h]; rfl
    rw [hQ] at hT_hi
    exact runSweepLo_sound 24 407 1 0 _ le_rfl (hbase_lo 24) sweep_g24_ok T hT_lo hT_hi
  · have hga30 : ga = 30 := by rw [hga_val, h]; rfl
    rw [hga30]; have hQ : qPlain (divIdx ga) = 153 := by rw [h]; rfl
    rw [hQ] at hT_hi
    exact runSweepLo_sound 30 153 1 0 _ le_rfl (hbase_lo 30) sweep_g30_ok T hT_lo hT_hi
  · have hga40 : ga = 40 := by rw [hga_val, h]; rfl
    rw [hga40]; have hQ : qPlain (divIdx ga) = 419 := by rw [h]; rfl
    rw [hQ] at hT_hi
    exact runSweepLo_sound 40 419 1 0 _ le_rfl (hbase_lo 40) sweep_g40_ok T hT_lo hT_hi
  · have hga60 : ga = 60 := by rw [hga_val, h]; rfl
    rw [hga60]; have hQ : qPlain (divIdx ga) = 206 := by rw [h]; rfl
    rw [hQ] at hT_hi
    exact runSweepLo_sound 60 206 1 0 _ le_rfl (hbase_lo 60) sweep_g60_ok T hT_lo hT_hi
  · have hga120 : ga = 120 := by rw [hga_val, h]; rfl
    rw [hga120]; have hQ : qPlain (divIdx ga) = 481 := by rw [h]; rfl
    rw [hQ] at hT_hi
    exact runSweepLo_sound 120 481 1 0 _ le_rfl (hbase_lo 120) sweep_g120_ok T hT_lo hT_hi

/-- Exact finite total-weight bound `W_tot(n) < 4699 / 4620` for all `201 ≤ n ≤ 6717`. -/
lemma wtot_lt_chen_201_6717 {n : ℕ} (hn1 : 201 ≤ n) (hn2 : n ≤ 6717) :
    ∑ m ∈ Finset.Icc 1 n, w120 n m < 4699 / 4620 := by
  have hmult1 : multiples n 1 = Finset.Icc 1 n := by
    ext m; simp [multiples]
  have heq := mul_sum_multiples_eq_sum_evReal (n := n) (a := 1) le_rfl (by omega)
  simp only [Nat.cast_one, one_mul, hmult1, Nat.gcd_one_left, Nat.div_one] at heq
  rw [heq]
  have hbase_lo : ((0 : ℤ) : ℝ) / (SCALE_INT : ℝ) ≤
      ∑ u ∈ Finset.Icc 420 (420 * 1 - 1), evReal 1 u := by simp
  have hbase_hi : ∑ u ∈ Finset.Icc 420 (420 * 1 - 1), evReal 1 u ≤
      ((0 : ℤ) : ℝ) / (SCALE_INT : ℝ) := by simp
  exact (runSweepBoth_sound 12896 1 0 0 _ _ le_rfl hbase_lo hbase_hi sweep1_all_ok).2
    n (by omega) (by omega) hn1 hn2

/-! ### Section 5: Möbius-ray decomposition and harmonic-vs-logarithm bounds -/

lemma foldl_add_eq_sum {α : Type*} (f : α → ℤ) (l : List α) (init : ℤ) :
    l.foldl (fun acc x ↦ acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

lemma mobius_reconstruct {j ei : ℕ} (hj : j < 11) (hei : ei < 16) :
    (hVal j ei : ℝ) =
      ∑ di ∈ Finset.range 16,
        if divVal di ∣ divVal ei then
          ∑ i ∈ Finset.range (j + 1), (deltaVal i di : ℝ)
        else 0 := by
  have h0 : (List.range 11).all (fun j ↦ (List.range 16).all fun ei ↦
      (List.range 16).foldl (fun acc di ↦
        if divVal ei % divVal di == 0 then
          acc + (List.range (j + 1)).foldl (fun s i ↦ s + deltaVal i di) 0
        else acc) 0 == (hVal j ei : ℤ)) = true := mobius_id_ok
  have h1 := List.all_eq_true.mp h0 j (List.mem_range.mpr hj)
  have h2 := beq_iff_eq.mp (List.all_eq_true.mp h1 ei (List.mem_range.mpr hei))
  have hinner : ∀ di,
      (List.range (j + 1)).foldl (fun s i ↦ s + deltaVal i di) 0 =
        ∑ i ∈ Finset.range (j + 1), deltaVal i di := by
    intro di
    rw [foldl_add_eq_sum, zero_add, ← List.sum_toFinset _ List.nodup_range]
    congr 1
    ext x; simp
  have houter :
      (List.range 16).foldl (fun acc di ↦
        if divVal ei % divVal di == 0 then
          acc + (List.range (j + 1)).foldl (fun s i ↦ s + deltaVal i di) 0
        else acc) 0 =
      ∑ di ∈ Finset.range 16,
        if divVal di ∣ divVal ei then ∑ i ∈ Finset.range (j + 1), deltaVal i di else 0 := by
    have hstep : (fun acc di ↦
        if divVal ei % divVal di == 0 then
          acc + (List.range (j + 1)).foldl (fun s i ↦ s + deltaVal i di) 0
        else acc) =
      (fun acc di ↦ acc +
        if divVal di ∣ divVal ei then ∑ i ∈ Finset.range (j + 1), deltaVal i di else 0) := by
      funext acc di
      rw [hinner di]
      by_cases hd : divVal di ∣ divVal ei
      · have hmod : (divVal ei % divVal di == 0) = true :=
          beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd)
        simp [hd, hmod]
      · have hmod : (divVal ei % divVal di == 0) = false := by
          cases hc : (divVal ei % divVal di == 0)
          · rfl
          · exact absurd (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hc)) hd
        simp [hd, hmod]
    rw [hstep, foldl_add_eq_sum, zero_add, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  rw [houter] at h2
  have hcast : ((∑ di ∈ Finset.range 16,
      if divVal di ∣ divVal ei then ∑ i ∈ Finset.range (j + 1), deltaVal i di else 0 : ℤ) : ℝ) =
      ((hVal j ei : ℤ) : ℝ) := congrArg (Int.cast : ℤ → ℝ) h2
  push_cast at hcast
  exact hcast.symm

lemma ray_indicator_partition {n m i : ℕ} (hmn : m ≤ n) (hi : i < 11) :
    (∑ j ∈ Finset.range 11,
      if tNum j * n < tDen j * m ∧ tDen (j + 1) * m ≤ tNum (j + 1) * n then
        if i ≤ j then (1 : ℝ) else 0
      else 0) =
    if tNum i * n < tDen i * m then 1 else 0 := by
  have hle_imp : ∀ {j1 j2 : ℕ}, j1 ≤ j2 → j2 < 12 →
      tDen j1 * m ≤ tNum j1 * n → tDen j2 * m ≤ tNum j2 * n := by
    intro j1 j2 h12 hj2 hle
    have htm := t_mono h12 hj2
    have hdj1 : 0 < tDen j1 := tDen_pos (by omega)
    have hmul : (tDen j2 * m) * tDen j1 ≤ (tNum j2 * n) * tDen j1 := by
      calc (tDen j2 * m) * tDen j1 = tDen j2 * (tDen j1 * m) := by ring
        _ ≤ tDen j2 * (tNum j1 * n) := Nat.mul_le_mul_left _ hle
        _ = (tNum j1 * tDen j2) * n := by ring
        _ ≤ (tNum j2 * tDen j1) * n := Nat.mul_le_mul_right _ htm
        _ = (tNum j2 * n) * tDen j1 := by ring
    exact Nat.le_of_mul_le_mul_right hmul hdj1
  by_cases hgt : tNum i * n < tDen i * m
  · simp only [hgt, ↓reduceIte]
    -- Find unique j ∈ [i, 10] with tNum j * n < tDen j * m ∧ tDen (j+1) * m ≤ tNum (j+1) * n
    have h11 : tDen 11 * m ≤ tNum 11 * n := by simp [tDen, tNum, hmn]
    have hex : ∃ j ∈ Finset.range 11,
        i ≤ j ∧ tNum j * n < tDen j * m ∧ tDen (j + 1) * m ≤ tNum (j + 1) * n := by
      -- Induction downward from 11
      suffices ∀ k, i < k → k ≤ 11 → tDen k * m ≤ tNum k * n →
          ∃ j, i ≤ j ∧ j < k ∧ tNum j * n < tDen j * m ∧ tDen (j + 1) * m ≤ tNum (j + 1) * n by
        rcases this 11 (by omega) le_rfl h11 with ⟨j, hj1, hj2, hj3, hj4⟩
        exact ⟨j, Finset.mem_range.mpr hj2, hj1, hj3, hj4⟩
      intro k
      induction k with
      | zero => intro h _; omega
      | succ k ih =>
        intro hik hk11 hle_k1
        by_cases hle_k : tDen k * m ≤ tNum k * n
        · have hik' : i < k := by
            by_contra hle
            have : k = i := by omega
            subst this; omega
          rcases ih hik' (by omega) hle_k with ⟨j, h1, h2, h3, h4⟩
          exact ⟨j, h1, by omega, h3, h4⟩
        · exact ⟨k, by omega, by omega, by omega, hle_k1⟩
    rcases hex with ⟨j0, hj0_mem, hj0_ge, hj0_lt, hj0_le⟩
    rw [Finset.sum_eq_single j0]
    · simp [hj0_lt, hj0_le, hj0_ge]
    · intro j hj hne
      have hj11 : j < 11 := Finset.mem_range.mp hj
      have hj011 : j0 < 11 := Finset.mem_range.mp hj0_mem
      split_ifs with hc _
      · exfalso
        by_cases hlt : j < j0
        · have := hle_imp (show j + 1 ≤ j0 by omega) (by omega) hc.2
          omega
        · have := hle_imp (show j0 + 1 ≤ j by omega) (by omega) hj0_le
          omega
      · rfl
      · rfl
    · intro hnot; exact absurd hj0_mem hnot
  · simp only [hgt, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro j hj
    have hj11 : j < 11 := Finset.mem_range.mp hj
    split_ifs with hc hij
    · exfalso
      have := hle_imp hij (by omega) (by omega)
      omega
    · rfl
    · rfl

lemma w120_eq_mobius_ray {n m : ℕ} (hmn : m ≤ n) :
    w120 n m = (1 / (S_CERT : ℝ)) *
      ∑ di ∈ Finset.range 16, ∑ i ∈ Finset.range 11,
        if divVal di ∣ m ∧ tNum i * n < tDen i * m then
          (deltaVal i di : ℝ) / (m : ℝ)
        else 0 := by
  unfold w120
  set ei := divIdx (Nat.gcd m 120)
  have hei : ei < 16 := divIdx_lt_16 _
  have hgcd_eq : divVal ei = Nat.gcd m 120 :=
    divVal_divIdx_of_dvd (gcd_120_pos m) (Nat.gcd_dvd_right m 120)
  have hstep1 :
      (∑ j ∈ Finset.range 11,
        if tNum j * n < tDen j * m ∧ tDen (j + 1) * m ≤ tNum (j + 1) * n then
          (hVal j ei : ℝ) / ((S_CERT : ℝ) * (m : ℝ))
        else 0) =
      (1 / (S_CERT : ℝ)) * ∑ di ∈ Finset.range 16, ∑ i ∈ Finset.range 11,
        (if divVal di ∣ divVal ei then (deltaVal i di : ℝ) / (m : ℝ) else 0) *
        (∑ j ∈ Finset.range 11,
          if tNum j * n < tDen j * m ∧ tDen (j + 1) * m ≤ tNum (j + 1) * n then
            if i ≤ j then (1 : ℝ) else 0
          else 0) := by
    have hrhs_in : ∀ j ∈ Finset.range 11,
        (if tNum j * n < tDen j * m ∧ tDen (j + 1) * m ≤ tNum (j + 1) * n then
          (hVal j ei : ℝ) / ((S_CERT : ℝ) * (m : ℝ)) else 0) =
        (1 / (S_CERT : ℝ)) * ∑ di ∈ Finset.range 16, ∑ i ∈ Finset.range 11,
          (if divVal di ∣ divVal ei then (deltaVal i di : ℝ) / (m : ℝ) else 0) *
          (if tNum j * n < tDen j * m ∧ tDen (j + 1) * m ≤ tNum (j + 1) * n then
            if i ≤ j then (1 : ℝ) else 0 else 0) := by
      intro j hj
      have hj11 : j < 11 := Finset.mem_range.mp hj
      by_cases hc : tNum j * n < tDen j * m ∧ tDen (j + 1) * m ≤ tNum (j + 1) * n
      · simp only [hc, and_self, ↓reduceIte, mobius_reconstruct hj11 hei]
        rw [Finset.sum_div, Finset.mul_sum]
        have hS : (1 / (S_CERT : ℝ)) * ∑ di ∈ Finset.range 16,
            ∑ i ∈ Finset.range 11,
              (if divVal di ∣ divVal ei then (deltaVal i di : ℝ) / (m : ℝ) else 0) *
              (if i ≤ j then (1 : ℝ) else 0) =
            ∑ di ∈ Finset.range 16,
              (if divVal di ∣ divVal ei then
                ∑ i ∈ Finset.range (j + 1), (deltaVal i di : ℝ) else 0) /
              ((S_CERT : ℝ) * (m : ℝ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro di _
          by_cases hd : divVal di ∣ divVal ei
          · simp only [hd, ↓reduceIte]
            have hsum_i : (∑ i ∈ Finset.range 11,
                ((deltaVal i di : ℝ) / (m : ℝ)) * (if i ≤ j then (1 : ℝ) else 0)) =
                (∑ i ∈ Finset.range (j + 1), (deltaVal i di : ℝ)) / (m : ℝ) := by
              rw [Finset.sum_div]
              have hsub : Finset.range (j + 1) ⊆ Finset.range 11 := by
                intro i hi; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)
              rw [← Finset.sum_subset hsub]
              · apply Finset.sum_congr rfl
                intro i hi
                have : i ≤ j := by have := Finset.mem_range.mp hi; omega
                simp [this]
              · intro i _ hnot
                have : ¬ i ≤ j := by intro h; exact hnot (Finset.mem_range.mpr (by omega))
                simp [this]
            rw [hsum_i]; ring
          · simp [hd]
        rw [← Finset.mul_sum, hS, ← Finset.sum_div]
      · simp [hc]
    rw [Finset.sum_congr rfl hrhs_in, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro di _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum]
  rw [hstep1]
  congr 1
  apply Finset.sum_congr rfl
  intro di hdi
  have hdi16 : di < 16 := Finset.mem_range.mp hdi
  have hd_dvd_120 : divVal di ∣ 120 := (divVal_pos_dvd hdi16).2
  have hdvd_iff : divVal di ∣ divVal ei ↔ divVal di ∣ m := by
    rw [hgcd_eq]
    exact ⟨fun h ↦ dvd_trans h (Nat.gcd_dvd_left m 120), fun h ↦ Nat.dvd_gcd h hd_dvd_120⟩
  apply Finset.sum_congr rfl
  intro i hi
  rw [ray_indicator_partition hmn (Finset.mem_range.mp hi)]
  simp only [hdvd_iff]
  by_cases h1 : divVal di ∣ m <;> by_cases h2 : tNum i * n < tDen i * m <;> simp [h1, h2]

/-! ### Section 6: Elementary harmonic-vs-logarithm bounds on ray sums -/

lemma inv_le_log_sub_m {m : ℕ} (hm : 2 ≤ m) :
    (1 : ℝ) / m ≤ Real.log m - Real.log ((m : ℝ) - 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
  rw [Real.log_div hm1_pos.ne' hm_pos.ne'] at h
  have hsub : ((m : ℝ) - 1) / (m : ℝ) - 1 = -(1 / (m : ℝ)) := by field_simp; ring
  linarith

lemma log_sub_le_inv_m {m : ℕ} (hm : 1 ≤ m) :
    Real.log ((m : ℝ) + 1) - Real.log m ≤ (1 : ℝ) / m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
  rw [Real.log_div hm1_pos.ne' hm_pos.ne'] at h
  have hsub : ((m : ℝ) + 1) / (m : ℝ) - 1 = 1 / (m : ℝ) := by field_simp; ring
  linarith

lemma harmonic_Ioc_le_log {A B : ℕ} (_hA : 1 ≤ A) (hAB : A ≤ B) :
    ∑ u ∈ Finset.Ioc A B, (1 : ℝ) / u ≤ Real.log B - Real.log A := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ B hAB ih =>
    rw [Finset.sum_Ioc_succ_top (by omega)]
    have h1 := inv_le_log_sub_m (m := B + 1) (by omega)
    have hcast : ((B + 1 : ℕ) : ℝ) - 1 = (B : ℝ) := by push_cast; ring
    rw [hcast] at h1
    linarith

lemma log_le_harmonic_Ioc {A B : ℕ} (_hA : 1 ≤ A) (hAB : A ≤ B) :
    Real.log ((B + 1 : ℕ) : ℝ) - Real.log ((A + 1 : ℕ) : ℝ) ≤ ∑ u ∈ Finset.Ioc A B, (1 : ℝ) / u := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ B hAB ih =>
    rw [Finset.sum_Ioc_succ_top (by omega)]
    have h1 := log_sub_le_inv_m (m := B + 1) (by omega)
    have hc1 : ((B + 1 : ℕ) : ℝ) + 1 = ((B + 1 + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hc1] at h1
    linarith

lemma ray_sum_bounds {n a p q s : ℕ} (ha : 0 < a) (hp : 0 < p) (hq : 0 < q)
    (hs : 0 < s) (hpq : p < q) (hbig : q * s * a < p * n) :
    let Rsum := ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ (s * a) ∣ m ∧ p * n < q * m),
      (a : ℝ) / (m : ℝ)
    (1 / (s : ℝ)) * Real.log ((q : ℝ) / (p : ℝ)) - ((q : ℝ) * (a : ℝ)) / ((p : ℝ) * (n : ℝ)) ≤ Rsum ∧
    Rsum ≤ (1 / (s : ℝ)) * Real.log ((q : ℝ) / (p : ℝ)) +
      ((q : ℝ) * (a : ℝ)) / ((p : ℝ) * (n : ℝ) - (q : ℝ) * (s : ℝ) * (a : ℝ)) := by
  intro Rsum
  set A := (p * n) / (q * s * a)
  set B := n / (s * a)
  have hqsa_pos : 0 < q * s * a := by positivity
  have hsa_pos : 0 < s * a := by positivity
  have hA1 : 1 ≤ A := Nat.div_pos (le_of_lt hbig) hqsa_pos
  have hAB : A ≤ B := by
    rw [Nat.le_div_iff_mul_le hsa_pos]
    have h1 : A * (q * s * a) ≤ p * n := Nat.div_mul_le_self (p * n) (q * s * a)
    have h2 : A * (s * a) * q ≤ n * q := by
      have : p * n ≤ q * n := Nat.mul_le_mul_right n (le_of_lt hpq)
      linarith
    exact Nat.le_of_mul_le_mul_right h2 hq
  have hR_eq : Rsum = (1 / (s : ℝ)) * ∑ u ∈ Finset.Ioc A B, (1 : ℝ) / (u : ℝ) := by
    rw [Finset.mul_sum]
    symm
    apply Finset.sum_nbij (fun u ↦ u * (s * a))
    · intro u hu
      simp only [Finset.mem_Ioc] at hu
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hu_ge1 : 1 ≤ u := by omega
      have hle_n : u * (s * a) ≤ n := (Nat.le_div_iff_mul_le hsa_pos).mp hu.2
      have hlt_pn : p * n < q * (u * (s * a)) := by
        have h1 : p * n < u * (q * s * a) := (Nat.div_lt_iff_lt_mul hqsa_pos).mp hu.1
        linarith
      exact ⟨⟨by nlinarith, hle_n⟩, ⟨dvd_mul_left (s * a) u, hlt_pn⟩⟩
    · intro u1 _ u2 _ h; exact Nat.eq_of_mul_eq_mul_right hsa_pos h
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
      rcases hm.2.1 with ⟨u, rfl⟩
      refine ⟨u, ?_, mul_comm u (s * a)⟩
      simp only [Finset.mem_coe, Finset.mem_Ioc]
      refine ⟨?_, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul hqsa_pos]
        have := hm.2.2; linarith
      · rw [Nat.le_div_iff_mul_le hsa_pos]
        have := hm.1.2; linarith
    · intro u _
      have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp
  rw [hR_eq]
  have hp_r : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hs_r : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have ha_r : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hn_pos : 0 < n := by nlinarith
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hA_r : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_r : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff_pos : (0 : ℝ) < (p : ℝ) * (n : ℝ) - (q : ℝ) * (s : ℝ) * (a : ℝ) := by
    have : ((q * s * a : ℕ) : ℝ) < ((p * n : ℕ) : ℝ) := Nat.cast_lt.mpr hbig
    push_cast at this; linarith
  constructor
  · -- Lower bound
    have hlog := log_le_harmonic_Ioc hA1 hAB
    have hB1 : (n : ℝ) / ((s : ℝ) * (a : ℝ)) < ((B + 1 : ℕ) : ℝ) := by
      have : n < (B + 1) * (s * a) := by
        have hlt := Nat.lt_div_mul_add (a := n) hsa_pos
        change n < B * (s * a) + s * a at hlt
        linarith
      have hc : (n : ℝ) < ((B + 1 : ℕ) : ℝ) * ((s : ℝ) * (a : ℝ)) := by exact_mod_cast this
      exact (div_lt_iff₀ (by positivity)).mpr hc
    have hA1_ub : ((A + 1 : ℕ) : ℝ) ≤ ((p : ℝ) * (n : ℝ)) / ((q : ℝ) * (s : ℝ) * (a : ℝ)) + 1 := by
      have : A * (q * s * a) ≤ p * n := Nat.div_mul_le_self _ _
      have hc : (A : ℝ) * ((q : ℝ) * (s : ℝ) * (a : ℝ)) ≤ (p : ℝ) * (n : ℝ) := by exact_mod_cast this
      have hdiv : (A : ℝ) ≤ ((p : ℝ) * (n : ℝ)) / ((q : ℝ) * (s : ℝ) * (a : ℝ)) :=
        (le_div_iff₀ (by positivity)).mpr hc
      push_cast; linarith
    have hrat_ge : ((q : ℝ) / (p : ℝ)) / (1 + ((q : ℝ) * (s : ℝ) * (a : ℝ)) / ((p : ℝ) * (n : ℝ))) ≤
        ((B + 1 : ℕ) : ℝ) / ((A + 1 : ℕ) : ℝ) := by
      have hden_pos : (0 : ℝ) < 1 + ((q : ℝ) * (s : ℝ) * (a : ℝ)) / ((p : ℝ) * (n : ℝ)) := by positivity
      have hA1_pos : (0 : ℝ) < ((A + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_div_iff₀ hden_pos hA1_pos]
      have hident : ((q : ℝ) / (p : ℝ)) * (((p : ℝ) * (n : ℝ)) / ((q : ℝ) * (s : ℝ) * (a : ℝ)) + 1) =
          ((n : ℝ) / ((s : ℝ) * (a : ℝ))) * (1 + ((q : ℝ) * (s : ℝ) * (a : ℝ)) / ((p : ℝ) * (n : ℝ))) := by
        field_simp
      have h1 : ((q : ℝ) / (p : ℝ)) * ((A + 1 : ℕ) : ℝ) ≤
          ((q : ℝ) / (p : ℝ)) * (((p : ℝ) * (n : ℝ)) / ((q : ℝ) * (s : ℝ) * (a : ℝ)) + 1) :=
        mul_le_mul_of_nonneg_left hA1_ub (by positivity)
      have h2 : ((n : ℝ) / ((s : ℝ) * (a : ℝ))) * (1 + ((q : ℝ) * (s : ℝ) * (a : ℝ)) / ((p : ℝ) * (n : ℝ))) ≤
          ((B + 1 : ℕ) : ℝ) * (1 + ((q : ℝ) * (s : ℝ) * (a : ℝ)) / ((p : ℝ) * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hB1.le hden_pos.le
      linarith
    have hlog_ge : Real.log ((q : ℝ) / (p : ℝ)) - ((q : ℝ) * (s : ℝ) * (a : ℝ)) / ((p : ℝ) * (n : ℝ)) ≤
        Real.log ((B + 1 : ℕ) : ℝ) - Real.log ((A + 1 : ℕ) : ℝ) := by
      have hden_pos : (0 : ℝ) < 1 + ((q : ℝ) * (s : ℝ) * (a : ℝ)) / ((p : ℝ) * (n : ℝ)) := by positivity
      have hl1 := Real.log_le_log (by positivity) hrat_ge
      conv_lhs at hl1 => rw [Real.log_div (by positivity) hden_pos.ne']
      conv_rhs at hl1 => rw [Real.log_div (by positivity) (by positivity)]
      have hl2 := Real.log_le_sub_one_of_pos hden_pos
      linarith
    have hmul := mul_le_mul_of_nonneg_left (le_trans hlog_ge hlog) (show (0 : ℝ) ≤ 1 / (s : ℝ) by positivity)
    have hsimp : (1 / (s : ℝ)) * (Real.log ((q : ℝ) / (p : ℝ)) - ((q : ℝ) * (s : ℝ) * (a : ℝ)) / ((p : ℝ) * (n : ℝ))) =
        (1 / (s : ℝ)) * Real.log ((q : ℝ) / (p : ℝ)) - ((q : ℝ) * (a : ℝ)) / ((p : ℝ) * (n : ℝ)) := by
      field_simp
    linarith
  · -- Upper bound
    have hlog := harmonic_Ioc_le_log hA1 hAB
    have hB_ub : (B : ℝ) ≤ (n : ℝ) / ((s : ℝ) * (a : ℝ)) := by
      have : B * (s * a) ≤ n := Nat.div_mul_le_self _ _
      have hc : (B : ℝ) * ((s : ℝ) * (a : ℝ)) ≤ (n : ℝ) := by exact_mod_cast this
      exact (le_div_iff₀ (by positivity)).mpr hc
    have hA_lb : ((p : ℝ) * (n : ℝ)) / ((q : ℝ) * (s : ℝ) * (a : ℝ)) - 1 < (A : ℝ) := by
      have : p * n < (A + 1) * (q * s * a) := by
        have hlt := Nat.lt_div_mul_add (a := p * n) hqsa_pos
        change p * n < A * (q * s * a) + q * s * a at hlt
        linarith
      have hc : (p : ℝ) * (n : ℝ) < ((A : ℝ) + 1) * ((q : ℝ) * (s : ℝ) * (a : ℝ)) := by exact_mod_cast this
      have hdiv : ((p : ℝ) * (n : ℝ)) / ((q : ℝ) * (s : ℝ) * (a : ℝ)) < (A : ℝ) + 1 :=
        (div_lt_iff₀ (by positivity)).mpr hc
      linarith
    have hA_lb_pos : (0 : ℝ) < ((p : ℝ) * (n : ℝ)) / ((q : ℝ) * (s : ℝ) * (a : ℝ)) - 1 := by
      have hgt1 : (1 : ℝ) < ((p : ℝ) * (n : ℝ)) / ((q : ℝ) * (s : ℝ) * (a : ℝ)) := by
        rw [one_lt_div (by positivity)]; linarith
      linarith
    have hrat_le : (B : ℝ) / (A : ℝ) ≤
        ((q : ℝ) / (p : ℝ)) * (1 + ((q : ℝ) * (s : ℝ) * (a : ℝ)) / ((p : ℝ) * (n : ℝ) - (q : ℝ) * (s : ℝ) * (a : ℝ))) := by
      have hident : ((q : ℝ) / (p : ℝ)) *
          (1 + ((q : ℝ) * (s : ℝ) * (a : ℝ)) / ((p : ℝ) * (n : ℝ) - (q : ℝ) * (s : ℝ) * (a : ℝ))) =
          ((n : ℝ) / ((s : ℝ) * (a : ℝ))) / (((p : ℝ) * (n : ℝ)) / ((q : ℝ) * (s : ℝ) * (a : ℝ)) - 1) := by
        have hne1 : (p : ℝ) * (n : ℝ) - (q : ℝ) * (s : ℝ) * (a : ℝ) ≠ 0 := hdiff_pos.ne'
        have hne2 : ((p : ℝ) * (n : ℝ)) / ((q : ℝ) * (s : ℝ) * (a : ℝ)) - 1 ≠ 0 := hA_lb_pos.ne'
        field_simp
        ring
      rw [hident, div_le_div_iff₀ hA_r hA_lb_pos]
      have h1 : (B : ℝ) * (((p : ℝ) * (n : ℝ)) / ((q : ℝ) * (s : ℝ) * (a : ℝ)) - 1) ≤
          ((n : ℝ) / ((s : ℝ) * (a : ℝ))) * (((p : ℝ) * (n : ℝ)) / ((q : ℝ) * (s : ℝ) * (a : ℝ)) - 1) :=
        mul_le_mul_of_nonneg_right hB_ub hA_lb_pos.le
      have h2 : ((n : ℝ) / ((s : ℝ) * (a : ℝ))) * (((p : ℝ) * (n : ℝ)) / ((q : ℝ) * (s : ℝ) * (a : ℝ)) - 1) ≤
          ((n : ℝ) / ((s : ℝ) * (a : ℝ))) * (A : ℝ) :=
        mul_le_mul_of_nonneg_left hA_lb.le (by positivity)
      linarith
    have hlog_le : Real.log (B : ℝ) - Real.log (A : ℝ) ≤
        Real.log ((q : ℝ) / (p : ℝ)) + ((q : ℝ) * (s : ℝ) * (a : ℝ)) / ((p : ℝ) * (n : ℝ) - (q : ℝ) * (s : ℝ) * (a : ℝ)) := by
      have hfac_pos : (0 : ℝ) < 1 + ((q : ℝ) * (s : ℝ) * (a : ℝ)) / ((p : ℝ) * (n : ℝ) - (q : ℝ) * (s : ℝ) * (a : ℝ)) := by positivity
      have hl1 := Real.log_le_log (div_pos hB_r hA_r) hrat_le
      rw [Real.log_div hB_r.ne' hA_r.ne', Real.log_mul (by positivity) hfac_pos.ne'] at hl1
      have hl2 := Real.log_le_sub_one_of_pos hfac_pos
      linarith
    have hmul := mul_le_mul_of_nonneg_left (le_trans hlog hlog_le) (show (0 : ℝ) ≤ 1 / (s : ℝ) by positivity)
    have hsimp : (1 / (s : ℝ)) * (Real.log ((q : ℝ) / (p : ℝ)) +
          ((q : ℝ) * (s : ℝ) * (a : ℝ)) / ((p : ℝ) * (n : ℝ) - (q : ℝ) * (s : ℝ) * (a : ℝ))) =
        (1 / (s : ℝ)) * Real.log ((q : ℝ) / (p : ℝ)) +
          ((q : ℝ) * (a : ℝ)) / ((p : ℝ) * (n : ℝ) - (q : ℝ) * (s : ℝ) * (a : ℝ)) := by
      field_simp
    linarith

/-! ### Section 7: Exact `10^8`-scaled rational brackets for the 11 logarithms -/

def LOG_SCALE : ℕ := 100000000

def logLo : ℕ → ℕ
  | 0 => 69314717 | 1 => 55961578 | 2 => 51082561 | 3 => 47000362
  | 4 => 40546510 | 5 => 33647223 | 6 => 28768206 | 7 => 22314354
  | 8 => 18232155 | 9 => 15415067 | _ => 13353138

def logHi : ℕ → ℕ
  | 0 => 69314719 | 1 => 55961580 | 2 => 51082563 | 3 => 47000364
  | 4 => 40546512 | 5 => 33647225 | 6 => 28768208 | 7 => 22314356
  | 8 => 18232157 | 9 => 15415069 | _ => 13353140

lemma log_brackets_of_exp {r lo hi : ℝ} (hr : 0 < r) (hlo0 : 0 ≤ lo) (hlo1 : lo ≤ 1)
    (hhi0 : 0 ≤ hi)
    (hub : (∑ m ∈ Finset.range 10, lo ^ m / (m.factorial : ℝ)) +
      lo ^ 10 * ((11 : ℝ) / ((Nat.factorial 10 : ℝ) * 10)) ≤ r)
    (hlb : r ≤ ∑ m ∈ Finset.range 10, hi ^ m / (m.factorial : ℝ)) :
    lo ≤ Real.log r ∧ Real.log r ≤ hi := by
  constructor
  · rw [Real.le_log_iff_exp_le hr]
    have habs : |lo| ≤ 1 := by rw [abs_of_nonneg hlo0]; exact hlo1
    have hb := Real.exp_bound habs (n := 10) (by norm_num)
    rw [abs_of_nonneg hlo0] at hb
    have hle := (abs_sub_le_iff.mp hb).1
    have h11 : ((Nat.succ 10 : ℕ) : ℝ) = 11 := by norm_num
    rw [h11] at hle
    linarith
  · rw [Real.log_le_iff_le_exp hr]
    exact le_trans hlb (Real.sum_le_exp_of_nonneg hhi0 10)

lemma log_bracket_all {j : ℕ} (hj : j < 11) :
    (logLo j : ℝ) / (LOG_SCALE : ℝ) ≤ Real.log ((tDen j : ℝ) / (tNum j : ℝ)) ∧
    Real.log ((tDen j : ℝ) / (tNum j : ℝ)) ≤ (logHi j : ℝ) / (LOG_SCALE : ℝ) := by
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact log_brackets_of_exp (by norm_num [tDen, tNum])
      (by norm_num [logLo, LOG_SCALE]) (by norm_num [logLo, LOG_SCALE])
      (by norm_num [logHi, LOG_SCALE])
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num [logLo, LOG_SCALE, tDen, tNum])
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num [logHi, LOG_SCALE, tDen, tNum])

/-! ### Section 8: Pure-integer `decide` verifiers for tail coverage and finite-`n` bounds -/

def B_TAIL : ℕ := 1000000000000 -- 10^12
def B_LOG_MULT : ℕ := 10000 -- B_TAIL / LOG_SCALE

def tailTermLB (ga y di j : ℕ) : ℤ :=
  let d := divVal di
  let s := d / Nat.gcd d ga
  let dm := deltaVal j di
  let pj := tNum j
  let qj := tDen j
  if 0 < dm then
    let ad : ℕ := dm.toNat;
    (((ad * logLo j * B_LOG_MULT) / s : ℕ) : ℤ) -
      (((ad * qj * B_TAIL + pj * y - 1) / (pj * y) : ℕ) : ℤ)
  else if dm < 0 then
    let ad : ℕ := (-dm).toNat;
    let den := pj * y - qj * s;
    -(((ad * logHi j * B_LOG_MULT + s - 1) / s : ℕ) : ℤ) -
      (((ad * qj * B_TAIL + den - 1) / den : ℕ) : ℤ)
  else 0

def checkTailGa (gai : ℕ) : Bool :=
  let ga := divVal gai
  let y := qPlain gai + 1
  let okDen := (List.range 16).all fun di ↦
    let d := divVal di
    let s := d / Nat.gcd d ga
    (List.range 11).all fun j ↦ decide (tDen j * s < tNum j * y)
  let sumLB : ℤ := (List.range 16).foldl (fun acc di ↦
    acc + (List.range 11).foldl (fun s j ↦ s + tailTermLB ga y di j) 0) 0
  okDen && decide ((S_CERT : ℤ) * (B_TAIL : ℤ) ≤ sumLB)

lemma checkTailAll_ok : (List.range 16).all checkTailGa = true := by decide

def nTermUB (nThr di j : ℕ) : ℤ :=
  let d := divVal di
  let dm := deltaVal j di
  let pj := tNum j
  let qj := tDen j
  if 0 < dm then
    let ad : ℕ := dm.toNat;
    let den := pj * nThr - qj * d;
    (((ad * logHi j * B_LOG_MULT + d - 1) / d : ℕ) : ℤ) +
      (((ad * qj * B_TAIL + den - 1) / den : ℕ) : ℤ)
  else if dm < 0 then
    let ad : ℕ := (-dm).toNat;
    -(((ad * logLo j * B_LOG_MULT) / d : ℕ) : ℤ) +
      (((ad * qj * B_TAIL + pj * nThr - 1) / (pj * nThr) : ℕ) : ℤ)
  else 0

def checkNThr (nThr numT denT : ℕ) : Bool :=
  let okDen := (List.range 16).all fun di ↦
    (List.range 11).all fun j ↦ decide (tDen j * divVal di < tNum j * nThr)
  let sumUB : ℤ := (List.range 16).foldl (fun acc di ↦
    acc + (List.range 11).foldl (fun s j ↦ s + nTermUB nThr di j) 0) 0
  okDen && decide (sumUB * (denT : ℤ) < (numT : ℤ) * (S_CERT : ℤ) * (B_TAIL : ℤ))

lemma checkNThr_chen_ok : checkNThr 6717 4699 4620 = true := by decide
lemma checkNThr_0079_ok : checkNThr 37650 10079 10000 = true := by decide
lemma checkNThr_0070_ok : checkNThr 68800 1007 1000 = true := by decide
lemma checkNThr_0065_ok : checkNThr 127400 10065 10000 = true := by decide

lemma nat_div_le_div_real (x d : ℕ) (hd : 0 < d) :
    ((x / d : ℕ) : ℝ) ≤ (x : ℝ) / (d : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hd)]
  exact_mod_cast Nat.div_mul_le_self x d

lemma div_real_le_nat_cdiv (x d : ℕ) (hd : 0 < d) :
    (x : ℝ) / (d : ℝ) ≤ (((x + d - 1) / d : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hd)]
  have h1 : x ≤ ((x + d - 1) / d) * d := by
    have hlt := Nat.lt_div_mul_add (a := x + d - 1) (b := d) hd
    omega
  exact_mod_cast h1

/-- Tail coverage for `n / a > qPlain (divIdx (gcd a 120))`. -/
lemma cov_large_q {n a : ℕ} (ha1 : 1 ≤ a) (_han : a ≤ n)
    (hq : qPlain (divIdx (Nat.gcd a 120)) < n / a) :
    (1 : ℝ) / a ≤ ∑ m ∈ multiples n a, w120 n m := by
  have ha0 : 0 < a := by omega
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha0
  rw [div_le_iff₀ ha_pos, mul_comm]
  set ga := Nat.gcd a 120
  set gai := divIdx ga
  have hgai : gai < 16 := divIdx_lt_16 ga
  have hga_eq : divVal gai = ga := divVal_divIdx_of_dvd (gcd_120_pos a) (Nat.gcd_dvd_right a 120)
  set y := qPlain gai + 1
  have hy_le : y * a ≤ n := (Nat.le_div_iff_mul_le ha0).mp (by omega)
  have hchk := List.all_eq_true.mp checkTailAll_ok gai (List.mem_range.mpr hgai)
  simp only [checkTailGa, hga_eq, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hokDen, hsum_ge⟩
  -- Rewrite LHS via Möbius-ray decomposition
  have hlhs : (a : ℝ) * ∑ m ∈ multiples n a, w120 n m =
      (1 / (S_CERT : ℝ)) * ∑ di ∈ Finset.range 16, ∑ j ∈ Finset.range 11,
        (deltaVal j di : ℝ) *
        ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦
            ((divVal di / Nat.gcd (divVal di) ga) * a) ∣ m ∧ tNum j * n < tDen j * m),
          (a : ℝ) / (m : ℝ) := by
    have h1 : (a : ℝ) * ∑ m ∈ multiples n a, w120 n m =
        (1 / (S_CERT : ℝ)) * ∑ di ∈ Finset.range 16, ∑ j ∈ Finset.range 11,
          (deltaVal j di : ℝ) *
          ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦
              a ∣ m ∧ divVal di ∣ m ∧ tNum j * n < tDen j * m),
            (a : ℝ) / (m : ℝ) := by
      have hm_eq : ∀ m ∈ multiples n a,
          (a : ℝ) * w120 n m =
            (1 / (S_CERT : ℝ)) * ∑ di ∈ Finset.range 16, ∑ j ∈ Finset.range 11,
              if divVal di ∣ m ∧ tNum j * n < tDen j * m then
                (deltaVal j di : ℝ) * ((a : ℝ) / (m : ℝ)) else 0 := by
        intro m hm
        have hmn : m ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
        rw [w120_eq_mobius_ray hmn]
        rw [← mul_assoc, mul_comm (a : ℝ), mul_assoc, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl; intro di _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        split_ifs <;> ring
      rw [Finset.mul_sum, Finset.sum_congr rfl hm_eq, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro di _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum, ← Finset.sum_filter, multiples, Finset.filter_filter]
    rw [h1]
    congr 1
    apply Finset.sum_congr rfl; intro di hdi
    have hdi16 : di < 16 := Finset.mem_range.mp hdi
    have hd_pd := divVal_pos_dvd hdi16
    apply Finset.sum_congr rfl; intro j _
    congr 1
    apply Finset.sum_congr _ (fun _ _ ↦ rfl)
    ext m
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    constructor
    · rintro ⟨⟨k, rfl⟩, hd_m, hlt⟩
      have hd_ka : divVal di ∣ k * a := by rwa [mul_comm]
      have hs_k : (divVal di / Nat.gcd (divVal di) ga) ∣ k :=
        (dvd_mul_iff_div_gcd hd_pd.1 hd_pd.2).mp hd_ka
      exact ⟨by rw [mul_comm a k]; exact Nat.mul_dvd_mul_right hs_k a, hlt⟩
    · rintro ⟨hs_m, hlt⟩
      have ha_m : a ∣ m := dvd_trans (dvd_mul_left a _) hs_m
      rcases ha_m with ⟨k, rfl⟩
      have hs_k : (divVal di / Nat.gcd (divVal di) ga) ∣ k := by
        rw [mul_comm a k] at hs_m
        exact (Nat.mul_dvd_mul_iff_right ha0).mp hs_m
      have hd_ka : divVal di ∣ k * a := (dvd_mul_iff_div_gcd hd_pd.1 hd_pd.2).mpr hs_k
      exact ⟨dvd_mul_right a k, by rw [mul_comm] at hd_ka; exact hd_ka, hlt⟩
  rw [hlhs]
  -- Lower bound each (di, j) term by (tailTermLB ga y di j : ℝ) / B_TAIL
  have hterm_ge : ∀ di ∈ Finset.range 16, ∀ j ∈ Finset.range 11,
      (tailTermLB ga y di j : ℝ) / (B_TAIL : ℝ) ≤
        (deltaVal j di : ℝ) *
        ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦
            ((divVal di / Nat.gcd (divVal di) ga) * a) ∣ m ∧ tNum j * n < tDen j * m),
          (a : ℝ) / (m : ℝ) := by
    intro di hdi j hj
    have hdi16 : di < 16 := Finset.mem_range.mp hdi
    have hj11 : j < 11 := Finset.mem_range.mp hj
    have hd_pd := divVal_pos_dvd hdi16
    set d := divVal di
    set s := d / Nat.gcd d ga
    have hs_pos : 0 < s := Nat.div_pos (Nat.le_of_dvd hd_pd.1 (Nat.gcd_dvd_left d ga))
      (Nat.gcd_pos_of_pos_left ga hd_pd.1)
    have hden_lt : tDen j * s < tNum j * y := by
      have h1 := List.all_eq_true.mp hokDen di (List.mem_range.mpr hdi16)
      have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj11)
      simpa [d, s, decide_eq_true_eq] using h2
    have hbig : tDen j * s * a < tNum j * n := by nlinarith
    have hpq : tNum j < tDen j := by
      have h1 := t_mono (show j ≤ 11 by omega) (by omega)
      have h2 := List.all_eq_true.mp t_strict_mono_ok j (List.mem_range.mpr hj11)
      simp only [decide_eq_true_eq] at h2
      have hlt11 : tNum j * tDen 11 < tNum 11 * tDen j := by
        have hm := t_mono (show j + 1 ≤ 11 by omega) (by omega)
        have hdj1 : 0 < tDen (j + 1) := tDen_pos (by omega)
        have : tNum j * tDen 11 * tDen (j + 1) < tNum 11 * tDen j * tDen (j + 1) := by
          calc tNum j * tDen 11 * tDen (j + 1)
              = (tNum j * tDen (j + 1)) * tDen 11 := by ring
            _ < (tNum (j + 1) * tDen j) * tDen 11 := Nat.mul_lt_mul_of_pos_right h2.2.2 (by simp [tDen])
            _ = (tNum (j + 1) * tDen 11) * tDen j := by ring
            _ ≤ (tNum 11 * tDen (j + 1)) * tDen j := Nat.mul_le_mul_right _ hm
            _ = tNum 11 * tDen j * tDen (j + 1) := by ring
        exact Nat.lt_of_mul_lt_mul_right this
      simp only [tNum, tDen, mul_one, one_mul] at hlt11
      exact hlt11
    have hrb := ray_sum_bounds ha0 (tNum_pos (by omega)) (tDen_pos (by omega)) hs_pos hpq hbig
    have hlb_log := log_bracket_all hj11
    have hB_pos : (0 : ℝ) < (B_TAIL : ℝ) := by norm_num [B_TAIL]
    have hLS_pos : (0 : ℝ) < (LOG_SCALE : ℝ) := by norm_num [LOG_SCALE]
    have hBM_pos : (0 : ℝ) < (B_LOG_MULT : ℝ) := by norm_num [B_LOG_MULT]
    have htn_pos : (0 : ℝ) < (tNum j : ℝ) := Nat.cast_pos.mpr (tNum_pos (by omega))
    have htd_pos : (0 : ℝ) < (tDen j : ℝ) := Nat.cast_pos.mpr (tDen_pos (by omega))
    have hs_r_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
    have hy_r_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpy_pos : 0 < tNum j * y := by have := tNum_pos (j := j) (by omega); positivity
    have hBT_eq : (B_TAIL : ℝ) = (LOG_SCALE : ℝ) * (B_LOG_MULT : ℝ) := by
      norm_num [B_TAIL, LOG_SCALE, B_LOG_MULT]
    dsimp only [tailTermLB]
    split_ifs with hpos hneg
    · set ad := (deltaVal j di).toNat
      have had : (deltaVal j di : ℝ) = (ad : ℝ) := by
        have : (ad : ℤ) = deltaVal j di := Int.toNat_of_nonneg (le_of_lt hpos)
        exact_mod_cast this.symm
      rw [had]
      have h1 : ((ad * logLo j * B_LOG_MULT / s : ℕ) : ℝ) / (B_TAIL : ℝ) ≤
          (ad : ℝ) * ((1 / (s : ℝ)) * Real.log ((tDen j : ℝ) / (tNum j : ℝ))) := by
        have hd1 := nat_div_le_div_real (ad * logLo j * B_LOG_MULT) s hs_pos
        have hstep : ((ad * logLo j * B_LOG_MULT / s : ℕ) : ℝ) / (B_TAIL : ℝ) ≤
            (ad : ℝ) * ((1 / (s : ℝ)) * ((logLo j : ℝ) / (LOG_SCALE : ℝ))) := by
          rw [hBT_eq]
          have : ((ad * logLo j * B_LOG_MULT : ℕ) : ℝ) / (s : ℝ) / ((LOG_SCALE : ℝ) * (B_LOG_MULT : ℝ)) =
              (ad : ℝ) * ((1 / (s : ℝ)) * ((logLo j : ℝ) / (LOG_SCALE : ℝ))) := by
            push_cast; field_simp
          linarith [div_le_div_of_nonneg_right hd1 (show (0 : ℝ) ≤ (LOG_SCALE : ℝ) * (B_LOG_MULT : ℝ) by positivity)]
        exact le_trans hstep (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlb_log.1 (by positivity)) (Nat.cast_nonneg _))
      have h2 : (ad : ℝ) * (((tDen j : ℝ) * (a : ℝ)) / ((tNum j : ℝ) * (n : ℝ))) ≤
          (((ad * tDen j * B_TAIL + tNum j * y - 1) / (tNum j * y) : ℕ) : ℝ) / (B_TAIL : ℝ) := by
        have hna_y : ((tDen j : ℝ) * (a : ℝ)) / ((tNum j : ℝ) * (n : ℝ)) ≤
            (tDen j : ℝ) / ((tNum j : ℝ) * (y : ℝ)) := by
          have hy_r : (y : ℝ) * (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast hy_le
          have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (mul_pos hy_r_pos ha_pos) hy_r
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have ht_nn : (0 : ℝ) ≤ (tNum j : ℝ) * (tDen j : ℝ) := by positivity
          nlinarith
        have hc := div_real_le_nat_cdiv (ad * tDen j * B_TAIL) (tNum j * y) hpy_pos
        have hstep : (ad : ℝ) * ((tDen j : ℝ) / ((tNum j : ℝ) * (y : ℝ))) ≤
            (((ad * tDen j * B_TAIL + tNum j * y - 1) / (tNum j * y) : ℕ) : ℝ) / (B_TAIL : ℝ) := by
          have hl : (ad : ℝ) * ((tDen j : ℝ) / ((tNum j : ℝ) * (y : ℝ))) =
              (((ad * tDen j * B_TAIL : ℕ) : ℝ) / ((tNum j * y : ℕ) : ℝ)) / (B_TAIL : ℝ) := by
            push_cast; field_simp
          rw [hl]
          exact div_le_div_of_nonneg_right hc hB_pos.le
        exact le_trans (mul_le_mul_of_nonneg_left hna_y (Nat.cast_nonneg _)) hstep
      have hmul_rb := mul_le_mul_of_nonneg_left hrb.1 (Nat.cast_nonneg ad)
      simp only [Int.cast_sub, Int.cast_natCast, sub_div]
      linarith
    · set ad := (-deltaVal j di).toNat
      have had : (deltaVal j di : ℝ) = -(ad : ℝ) := by
        have : (ad : ℤ) = -deltaVal j di := Int.toNat_of_nonneg (by omega)
        have hcast : (ad : ℝ) = -(deltaVal j di : ℝ) := by exact_mod_cast this
        linarith
      rw [had]
      have hden_pos : 0 < tNum j * y - tDen j * s := by omega
      have h1 : (ad : ℝ) * ((1 / (s : ℝ)) * Real.log ((tDen j : ℝ) / (tNum j : ℝ))) ≤
          (((ad * logHi j * B_LOG_MULT + s - 1) / s : ℕ) : ℝ) / (B_TAIL : ℝ) := by
        have hc := div_real_le_nat_cdiv (ad * logHi j * B_LOG_MULT) s hs_pos
        have hstep : (ad : ℝ) * ((1 / (s : ℝ)) * ((logHi j : ℝ) / (LOG_SCALE : ℝ))) ≤
            (((ad * logHi j * B_LOG_MULT + s - 1) / s : ℕ) : ℝ) / (B_TAIL : ℝ) := by
          rw [hBT_eq]
          have hl : (ad : ℝ) * ((1 / (s : ℝ)) * ((logHi j : ℝ) / (LOG_SCALE : ℝ))) =
              (((ad * logHi j * B_LOG_MULT : ℕ) : ℝ) / (s : ℝ)) / ((LOG_SCALE : ℝ) * (B_LOG_MULT : ℝ)) := by
            push_cast; field_simp
          rw [hl]
          exact div_le_div_of_nonneg_right hc (by positivity)
        exact le_trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlb_log.2 (by positivity)) (Nat.cast_nonneg _)) hstep
      have h2 : (ad : ℝ) * (((tDen j : ℝ) * (a : ℝ)) /
            ((tNum j : ℝ) * (n : ℝ) - (tDen j : ℝ) * (s : ℝ) * (a : ℝ))) ≤
          (((ad * tDen j * B_TAIL + (tNum j * y - tDen j * s) - 1) /
            (tNum j * y - tDen j * s) : ℕ) : ℝ) / (B_TAIL : ℝ) := by
        have hden_r : (0 : ℝ) < ((tNum j * y - tDen j * s : ℕ) : ℝ) := Nat.cast_pos.mpr hden_pos
        have hdiff_r : (0 : ℝ) < (tNum j : ℝ) * (n : ℝ) - (tDen j : ℝ) * (s : ℝ) * (a : ℝ) := by
          have : ((tDen j * s * a : ℕ) : ℝ) < ((tNum j * n : ℕ) : ℝ) := Nat.cast_lt.mpr hbig
          push_cast at this; linarith
        have hna_y : ((tDen j : ℝ) * (a : ℝ)) /
              ((tNum j : ℝ) * (n : ℝ) - (tDen j : ℝ) * (s : ℝ) * (a : ℝ)) ≤
            (tDen j : ℝ) / ((tNum j * y - tDen j * s : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ hdiff_r hden_r]
          have hy_r : (y : ℝ) * (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast hy_le
          have hsub : ((tNum j * y - tDen j * s : ℕ) : ℝ) =
              (tNum j : ℝ) * (y : ℝ) - (tDen j : ℝ) * (s : ℝ) := by
            rw [Nat.cast_sub (le_of_lt hden_lt)]; push_cast; ring
          rw [hsub]
          have : (0 : ℝ) ≤ (tDen j : ℝ) * (tNum j : ℝ) := by positivity
          nlinarith
        have hc := div_real_le_nat_cdiv (ad * tDen j * B_TAIL) (tNum j * y - tDen j * s) hden_pos
        have hstep : (ad : ℝ) * ((tDen j : ℝ) / ((tNum j * y - tDen j * s : ℕ) : ℝ)) ≤
            (((ad * tDen j * B_TAIL + (tNum j * y - tDen j * s) - 1) /
              (tNum j * y - tDen j * s) : ℕ) : ℝ) / (B_TAIL : ℝ) := by
          have hl : (ad : ℝ) * ((tDen j : ℝ) / ((tNum j * y - tDen j * s : ℕ) : ℝ)) =
              (((ad * tDen j * B_TAIL : ℕ) : ℝ) / ((tNum j * y - tDen j * s : ℕ) : ℝ)) / (B_TAIL : ℝ) := by
            push_cast; field_simp
          rw [hl]
          exact div_le_div_of_nonneg_right hc hB_pos.le
        exact le_trans (mul_le_mul_of_nonneg_left hna_y (Nat.cast_nonneg _)) hstep
      have hmul_rb := mul_le_mul_of_nonneg_left hrb.2 (Nat.cast_nonneg ad)
      simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, sub_div, neg_div]
      linarith
    · have hz : deltaVal j di = 0 := by omega
      simp [hz]
  -- Sum over di and j and compare with hsum_ge
  have hsum_fold :
      ((List.range 16).foldl (fun acc di ↦
        acc + (List.range 11).foldl (fun s j ↦ s + tailTermLB ga y di j) 0) 0 : ℤ) =
      ∑ di ∈ Finset.range 16, ∑ j ∈ Finset.range 11, tailTermLB ga y di j := by
    have hin : ∀ di, (List.range 11).foldl (fun s j ↦ s + tailTermLB ga y di j) 0 =
        ∑ j ∈ Finset.range 11, tailTermLB ga y di j := by
      intro di
      rw [foldl_add_eq_sum, zero_add, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    have hout : (fun acc di ↦ acc + (List.range 11).foldl (fun s j ↦ s + tailTermLB ga y di j) 0) =
        (fun acc di ↦ acc + ∑ j ∈ Finset.range 11, tailTermLB ga y di j) := by
      funext acc di; rw [hin di]
    rw [hout, foldl_add_eq_sum, zero_add, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  rw [hsum_fold] at hsum_ge
  have hsum_ge_r : (S_CERT : ℝ) ≤
      (∑ di ∈ Finset.range 16, ∑ j ∈ Finset.range 11, (tailTermLB ga y di j : ℝ) / (B_TAIL : ℝ)) := by
    have hB_pos : (0 : ℝ) < (B_TAIL : ℝ) := by norm_num [B_TAIL]
    have hc : (((S_CERT : ℤ) * (B_TAIL : ℤ) : ℤ) : ℝ) ≤
        ((∑ di ∈ Finset.range 16, ∑ j ∈ Finset.range 11, tailTermLB ga y di j : ℤ) : ℝ) :=
      Int.cast_le.mpr hsum_ge
    push_cast at hc
    simp_rw [← Finset.sum_div]
    exact (le_div_iff₀ hB_pos).mpr hc
  have hS_pos : (0 : ℝ) < (S_CERT : ℝ) := by norm_num [S_CERT]
  have htot := Finset.sum_le_sum (fun di hdi ↦ Finset.sum_le_sum (fun j hj ↦ hterm_ge di hdi j hj))
  have hcomb : (S_CERT : ℝ) ≤ _ := le_trans hsum_ge_r htot
  have := mul_le_mul_of_nonneg_left hcomb (show (0 : ℝ) ≤ 1 / (S_CERT : ℝ) by positivity)
  rw [one_div_mul_cancel hS_pos.ne'] at this
  exact this

/-- Universal coverage of `w120`: EVERY `a ∈ [1, n]` is covered for EVERY `n : ℕ`! -/
theorem w120_covers_all {n a : ℕ} (ha1 : 1 ≤ a) (han : a ≤ n) :
    (1 : ℝ) / a ≤ ∑ m ∈ multiples n a, w120 n m := by
  by_cases hq : n / a ≤ qPlain (divIdx (Nat.gcd a 120))
  · exact cov_small_q ha1 han hq
  · exact cov_large_q ha1 han (by omega)

/-- General analytical upper bound on `∑ m ∈ Finset.Icc 1 n, w120 n m` for all `n ≥ nThr`. -/
lemma wtot_lt_of_checkNThr {nThr numT denT n : ℕ} (hdenT : 0 < denT) (hn : nThr ≤ n)
    (hchk : checkNThr nThr numT denT = true) :
    ∑ m ∈ Finset.Icc 1 n, w120 n m < (numT : ℝ) / (denT : ℝ) := by
  simp only [checkNThr, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hokDen, hsum_lt⟩
  have hlhs : ∑ m ∈ Finset.Icc 1 n, w120 n m =
      (1 / (S_CERT : ℝ)) * ∑ di ∈ Finset.range 16, ∑ j ∈ Finset.range 11,
        (deltaVal j di : ℝ) *
        ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ divVal di ∣ m ∧ tNum j * n < tDen j * m),
          (1 : ℝ) / (m : ℝ) := by
    have hm_eq : ∀ m ∈ Finset.Icc 1 n, w120 n m =
        (1 / (S_CERT : ℝ)) * ∑ di ∈ Finset.range 16, ∑ j ∈ Finset.range 11,
          if divVal di ∣ m ∧ tNum j * n < tDen j * m then
            (deltaVal j di : ℝ) * ((1 : ℝ) / (m : ℝ)) else 0 := by
      intro m hm
      rw [w120_eq_mobius_ray (Finset.mem_Icc.mp hm).2]
      congr 1; apply Finset.sum_congr rfl; intro di _
      apply Finset.sum_congr rfl; intro j _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hm_eq, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro di _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.mul_sum, ← Finset.sum_filter]
  rw [hlhs]
  have hterm_le : ∀ di ∈ Finset.range 16, ∀ j ∈ Finset.range 11,
      (deltaVal j di : ℝ) *
        ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ divVal di ∣ m ∧ tNum j * n < tDen j * m),
          (1 : ℝ) / (m : ℝ) ≤
      (nTermUB nThr di j : ℝ) / (B_TAIL : ℝ) := by
    intro di hdi j hj
    have hdi16 : di < 16 := Finset.mem_range.mp hdi
    have hj11 : j < 11 := Finset.mem_range.mp hj
    have hd_pd := divVal_pos_dvd hdi16
    set d := divVal di
    have hden_lt : tDen j * d < tNum j * nThr := by
      have h1 := List.all_eq_true.mp hokDen di (List.mem_range.mpr hdi16)
      have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj11)
      simpa [d, decide_eq_true_eq] using h2
    have hbig : tDen j * d * 1 < tNum j * n := by nlinarith
    have hpq : tNum j < tDen j := by
      have h2 := List.all_eq_true.mp t_strict_mono_ok j (List.mem_range.mpr hj11)
      simp only [decide_eq_true_eq] at h2
      have hm := t_mono (show j + 1 ≤ 11 by omega) (by omega)
      have hdj1 : 0 < tDen (j + 1) := tDen_pos (by omega)
      have hlt11 : tNum j * tDen 11 < tNum 11 * tDen j := by
        have : tNum j * tDen 11 * tDen (j + 1) < tNum 11 * tDen j * tDen (j + 1) := by
          calc tNum j * tDen 11 * tDen (j + 1)
              = (tNum j * tDen (j + 1)) * tDen 11 := by ring
            _ < (tNum (j + 1) * tDen j) * tDen 11 := Nat.mul_lt_mul_of_pos_right h2.2.2 (by simp [tDen])
            _ = (tNum (j + 1) * tDen 11) * tDen j := by ring
            _ ≤ (tNum 11 * tDen (j + 1)) * tDen j := Nat.mul_le_mul_right _ hm
            _ = tNum 11 * tDen j * tDen (j + 1) := by ring
        exact Nat.lt_of_mul_lt_mul_right this
      simp only [tNum, tDen, mul_one, one_mul] at hlt11; exact hlt11
    have hrb := ray_sum_bounds (n := n) (a := 1) (p := tNum j) (q := tDen j) (s := d)
      one_pos (tNum_pos (by omega)) (tDen_pos (by omega)) hd_pd.1 hpq hbig
    simp only [Nat.cast_one, mul_one] at hrb
    have hlb_log := log_bracket_all hj11
    have hB_pos : (0 : ℝ) < (B_TAIL : ℝ) := by norm_num [B_TAIL]
    have hLS_pos : (0 : ℝ) < (LOG_SCALE : ℝ) := by norm_num [LOG_SCALE]
    have hBM_pos : (0 : ℝ) < (B_LOG_MULT : ℝ) := by norm_num [B_LOG_MULT]
    have htn_pos : (0 : ℝ) < (tNum j : ℝ) := Nat.cast_pos.mpr (tNum_pos (by omega))
    have htd_pos : (0 : ℝ) < (tDen j : ℝ) := Nat.cast_pos.mpr (tDen_pos (by omega))
    have hd_r_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pd.1
    have hBT_eq : (B_TAIL : ℝ) = (LOG_SCALE : ℝ) * (B_LOG_MULT : ℝ) := by
      norm_num [B_TAIL, LOG_SCALE, B_LOG_MULT]
    have hpn_pos : 0 < tNum j * nThr := by have := tNum_pos (j := j) (by omega); omega
    dsimp only [nTermUB]
    split_ifs with hpos hneg
    · set ad := (deltaVal j di).toNat
      have had : (deltaVal j di : ℝ) = (ad : ℝ) := by
        have : (ad : ℤ) = deltaVal j di := Int.toNat_of_nonneg (le_of_lt hpos)
        exact_mod_cast this.symm
      rw [had]
      have hden_pos : 0 < tNum j * nThr - tDen j * d := by omega
      have h1 : (ad : ℝ) * ((1 / (d : ℝ)) * Real.log ((tDen j : ℝ) / (tNum j : ℝ))) ≤
          (((ad * logHi j * B_LOG_MULT + d - 1) / d : ℕ) : ℝ) / (B_TAIL : ℝ) := by
        have hc := div_real_le_nat_cdiv (ad * logHi j * B_LOG_MULT) d hd_pd.1
        have hstep : (ad : ℝ) * ((1 / (d : ℝ)) * ((logHi j : ℝ) / (LOG_SCALE : ℝ))) ≤
            (((ad * logHi j * B_LOG_MULT + d - 1) / d : ℕ) : ℝ) / (B_TAIL : ℝ) := by
          rw [hBT_eq]
          have hl : (ad : ℝ) * ((1 / (d : ℝ)) * ((logHi j : ℝ) / (LOG_SCALE : ℝ))) =
              (((ad * logHi j * B_LOG_MULT : ℕ) : ℝ) / (d : ℝ)) / ((LOG_SCALE : ℝ) * (B_LOG_MULT : ℝ)) := by
            push_cast; field_simp
          rw [hl]; exact div_le_div_of_nonneg_right hc (by positivity)
        exact le_trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlb_log.2 (by positivity)) (Nat.cast_nonneg _)) hstep
      have h2 : (ad : ℝ) * ((tDen j : ℝ) / ((tNum j : ℝ) * (n : ℝ) - (tDen j : ℝ) * (d : ℝ))) ≤
          (((ad * tDen j * B_TAIL + (tNum j * nThr - tDen j * d) - 1) /
            (tNum j * nThr - tDen j * d) : ℕ) : ℝ) / (B_TAIL : ℝ) := by
        have hden_r : (0 : ℝ) < ((tNum j * nThr - tDen j * d : ℕ) : ℝ) := Nat.cast_pos.mpr hden_pos
        have hdiff_r : (0 : ℝ) < (tNum j : ℝ) * (n : ℝ) - (tDen j : ℝ) * (d : ℝ) := by
          have : ((tDen j * d : ℕ) : ℝ) < ((tNum j * n : ℕ) : ℝ) := Nat.cast_lt.mpr (by nlinarith)
          push_cast at this; linarith
        have hn_mono : (tDen j : ℝ) / ((tNum j : ℝ) * (n : ℝ) - (tDen j : ℝ) * (d : ℝ)) ≤
            (tDen j : ℝ) / ((tNum j * nThr - tDen j * d : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ hdiff_r hden_r]
          have hsub : ((tNum j * nThr - tDen j * d : ℕ) : ℝ) =
              (tNum j : ℝ) * (nThr : ℝ) - (tDen j : ℝ) * (d : ℝ) := by
            rw [Nat.cast_sub (le_of_lt hden_lt)]; push_cast; ring
          rw [hsub]
          have hn_r : (nThr : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          have : (0 : ℝ) ≤ (tDen j : ℝ) * (tNum j : ℝ) := by positivity
          nlinarith
        have hc := div_real_le_nat_cdiv (ad * tDen j * B_TAIL) (tNum j * nThr - tDen j * d) hden_pos
        have hstep : (ad : ℝ) * ((tDen j : ℝ) / ((tNum j * nThr - tDen j * d : ℕ) : ℝ)) ≤
            (((ad * tDen j * B_TAIL + (tNum j * nThr - tDen j * d) - 1) /
              (tNum j * nThr - tDen j * d) : ℕ) : ℝ) / (B_TAIL : ℝ) := by
          have hl : (ad : ℝ) * ((tDen j : ℝ) / ((tNum j * nThr - tDen j * d : ℕ) : ℝ)) =
              (((ad * tDen j * B_TAIL : ℕ) : ℝ) / ((tNum j * nThr - tDen j * d : ℕ) : ℝ)) / (B_TAIL : ℝ) := by
            push_cast; field_simp
          rw [hl]; exact div_le_div_of_nonneg_right hc hB_pos.le
        exact le_trans (mul_le_mul_of_nonneg_left hn_mono (Nat.cast_nonneg _)) hstep
      have hmul_rb := mul_le_mul_of_nonneg_left hrb.2 (Nat.cast_nonneg ad)
      simp only [Int.cast_add, Int.cast_natCast, add_div]
      linarith
    · set ad := (-deltaVal j di).toNat
      have had : (deltaVal j di : ℝ) = -(ad : ℝ) := by
        have : (ad : ℤ) = -deltaVal j di := Int.toNat_of_nonneg (by omega)
        have hcast : (ad : ℝ) = -(deltaVal j di : ℝ) := by exact_mod_cast this
        linarith
      rw [had]
      have h1 : ((ad * logLo j * B_LOG_MULT / d : ℕ) : ℝ) / (B_TAIL : ℝ) ≤
          (ad : ℝ) * ((1 / (d : ℝ)) * Real.log ((tDen j : ℝ) / (tNum j : ℝ))) := by
        have hd1 := nat_div_le_div_real (ad * logLo j * B_LOG_MULT) d hd_pd.1
        have hstep : ((ad * logLo j * B_LOG_MULT / d : ℕ) : ℝ) / (B_TAIL : ℝ) ≤
            (ad : ℝ) * ((1 / (d : ℝ)) * ((logLo j : ℝ) / (LOG_SCALE : ℝ))) := by
          rw [hBT_eq]
          have : ((ad * logLo j * B_LOG_MULT : ℕ) : ℝ) / (d : ℝ) / ((LOG_SCALE : ℝ) * (B_LOG_MULT : ℝ)) =
              (ad : ℝ) * ((1 / (d : ℝ)) * ((logLo j : ℝ) / (LOG_SCALE : ℝ))) := by
            push_cast; field_simp
          linarith [div_le_div_of_nonneg_right hd1 (show (0 : ℝ) ≤ (LOG_SCALE : ℝ) * (B_LOG_MULT : ℝ) by positivity)]
        exact le_trans hstep (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlb_log.1 (by positivity)) (Nat.cast_nonneg _))
      have h2 : (ad : ℝ) * ((tDen j : ℝ) / ((tNum j : ℝ) * (n : ℝ))) ≤
          (((ad * tDen j * B_TAIL + tNum j * nThr - 1) / (tNum j * nThr) : ℕ) : ℝ) / (B_TAIL : ℝ) := by
        have hn_mono : (tDen j : ℝ) / ((tNum j : ℝ) * (n : ℝ)) ≤
            (tDen j : ℝ) / ((tNum j : ℝ) * (nThr : ℝ)) := by
          have hn_r : (nThr : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          have hnt_pos : (0 : ℝ) < (nThr : ℝ) := by
            have : 0 < nThr := by nlinarith [tNum_pos (j := j) (by omega)]
            exact Nat.cast_pos.mpr this
          have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hnt_pos hn_r
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (0 : ℝ) ≤ (tDen j : ℝ) * (tNum j : ℝ) := by positivity
          nlinarith
        have hc := div_real_le_nat_cdiv (ad * tDen j * B_TAIL) (tNum j * nThr) hpn_pos
        have hstep : (ad : ℝ) * ((tDen j : ℝ) / ((tNum j : ℝ) * (nThr : ℝ))) ≤
            (((ad * tDen j * B_TAIL + tNum j * nThr - 1) / (tNum j * nThr) : ℕ) : ℝ) / (B_TAIL : ℝ) := by
          have hl : (ad : ℝ) * ((tDen j : ℝ) / ((tNum j : ℝ) * (nThr : ℝ))) =
              (((ad * tDen j * B_TAIL : ℕ) : ℝ) / ((tNum j * nThr : ℕ) : ℝ)) / (B_TAIL : ℝ) := by
            push_cast; field_simp
          rw [hl]; exact div_le_div_of_nonneg_right hc hB_pos.le
        exact le_trans (mul_le_mul_of_nonneg_left hn_mono (Nat.cast_nonneg _)) hstep
      have hmul_rb := mul_le_mul_of_nonneg_left hrb.1 (Nat.cast_nonneg ad)
      simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast, add_div, neg_div]
      linarith
    · have hz : deltaVal j di = 0 := by omega
      simp [hz]
  have hsum_fold :
      ((List.range 16).foldl (fun acc di ↦
        acc + (List.range 11).foldl (fun s j ↦ s + nTermUB nThr di j) 0) 0 : ℤ) =
      ∑ di ∈ Finset.range 16, ∑ j ∈ Finset.range 11, nTermUB nThr di j := by
    have hin : ∀ di, (List.range 11).foldl (fun s j ↦ s + nTermUB nThr di j) 0 =
        ∑ j ∈ Finset.range 11, nTermUB nThr di j := by
      intro di
      rw [foldl_add_eq_sum, zero_add, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    have hout : (fun acc di ↦ acc + (List.range 11).foldl (fun s j ↦ s + nTermUB nThr di j) 0) =
        (fun acc di ↦ acc + ∑ j ∈ Finset.range 11, nTermUB nThr di j) := by
      funext acc di; rw [hin di]
    rw [hout, foldl_add_eq_sum, zero_add, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  rw [hsum_fold] at hsum_lt
  have htot := Finset.sum_le_sum (fun di hdi ↦ Finset.sum_le_sum (fun j hj ↦ hterm_le di hdi j hj))
  have hS_pos : (0 : ℝ) < (S_CERT : ℝ) := by norm_num [S_CERT]
  have hB_pos : (0 : ℝ) < (B_TAIL : ℝ) := by norm_num [B_TAIL]
  have hdenT_pos : (0 : ℝ) < (denT : ℝ) := Nat.cast_pos.mpr hdenT
  have hsum_lt_r :
      (1 / (S_CERT : ℝ)) *
        ∑ di ∈ Finset.range 16, ∑ j ∈ Finset.range 11, (nTermUB nThr di j : ℝ) / (B_TAIL : ℝ) <
      (numT : ℝ) / (denT : ℝ) := by
    have hc : (((∑ di ∈ Finset.range 16, ∑ j ∈ Finset.range 11, nTermUB nThr di j : ℤ) * (denT : ℤ) : ℤ) : ℝ) <
        (((numT : ℤ) * (S_CERT : ℤ) * (B_TAIL : ℤ) : ℤ) : ℝ) := Int.cast_lt.mpr hsum_lt
    push_cast at hc
    simp_rw [← Finset.sum_div]
    rw [one_div_mul_eq_div, div_div, div_lt_div_iff₀ (by positivity) hdenT_pos]
    linarith
  have hmul := mul_le_mul_of_nonneg_left htot (show (0 : ℝ) ≤ 1 / (S_CERT : ℝ) by positivity)
  linarith

/-! ### Section 9: Headline modular weight-packing theorems -/

theorem sum_le_wtot120 {n : ℕ} {A : Finset ℕ} (hA : IsLcmFree n A) :
    ∑ a ∈ A, (1 : ℝ) / a ≤ ∑ m ∈ Finset.Icc 1 n, w120 n m :=
  hA.sum_le_sum_weight (w120 n) (fun m _ ↦ w120_nonneg n m)
    (fun _ ha ↦ w120_covers_all (hA.mem_Icc ha).1 (hA.mem_Icc ha).2)

/-- For EVERY `n > 200` and EVERY LCM-free `A ⊆ {1, …, n}`,
`∑ a ∈ A, 1/a < 1/3 + 1/4 + 1/5 + 1/7 + 1/11` (`= 4699 / 4620`). -/
theorem sum_lt_chen_of_gt_200 {n : ℕ} (hn : 200 < n) {A : Finset ℕ} (hA : IsLcmFree n A) :
    ∑ a ∈ A, (1 : ℝ) / a < 1 / 3 + 1 / 4 + 1 / 5 + 1 / 7 + 1 / 11 := by
  have hpack := sum_le_wtot120 hA
  have hchen : (4699 / 4620 : ℝ) = 1 / 3 + 1 / 4 + 1 / 5 + 1 / 7 + 1 / 11 := by norm_num
  rw [← hchen]
  by_cases hle : n ≤ 6717
  · exact lt_of_le_of_lt hpack (wtot_lt_chen_201_6717 (by omega) hle)
  · have hlt := wtot_lt_of_checkNThr (nThr := 6717) (numT := 4699) (denT := 4620) (n := n)
      (by norm_num) (by omega) checkNThr_chen_ok
    norm_num at hlt
    linarith

/-- Strictly beats the `1.0079` 2-adic bound for all `n ≥ 37,650`. -/
theorem sum_lt_10079 {n : ℕ} (hn : 37650 ≤ n) {A : Finset ℕ} (hA : IsLcmFree n A) :
    ∑ a ∈ A, (1 : ℝ) / a < 10079 / 10000 := by
  have hpack := sum_le_wtot120 hA
  have hlt := wtot_lt_of_checkNThr (nThr := 37650) (numT := 10079) (denT := 10000) (n := n)
    (by norm_num) hn checkNThr_0079_ok
  norm_num at hlt
  linarith

/-- New pure-kernel upper bound `< 1.007` for all `n ≥ 68,800`. -/
theorem sum_lt_10070 {n : ℕ} (hn : 68800 ≤ n) {A : Finset ℕ} (hA : IsLcmFree n A) :
    ∑ a ∈ A, (1 : ℝ) / a < 1007 / 1000 := by
  have hpack := sum_le_wtot120 hA
  have hlt := wtot_lt_of_checkNThr (nThr := 68800) (numT := 1007) (denT := 1000) (n := n)
    (by norm_num) hn checkNThr_0070_ok
  norm_num at hlt
  linarith

/-- New pure-kernel upper bound `< 1.0065` for all `n ≥ 127,400` (already below Chen's `172,509`). -/
theorem sum_lt_10065 {n : ℕ} (hn : 127400 ≤ n) {A : Finset ℕ} (hA : IsLcmFree n A) :
    ∑ a ∈ A, (1 : ℝ) / a < 10065 / 10000 := by
  have hpack := sum_le_wtot120 hA
  have hlt := wtot_lt_of_checkNThr (nThr := 127400) (numT := 10065) (denT := 10000) (n := n)
    (by norm_num) hn checkNThr_0065_ok
  norm_num at hlt
  linarith

end Erdos542Proof

end
