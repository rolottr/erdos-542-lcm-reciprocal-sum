module

public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

@[expose] public section

namespace Erdos542Proof

/-- A set `A ⊆ {1, …, n}` such that `lcm(a, b) > n` for all distinct `a, b ∈ A`. -/
def IsLcmFree (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 n ∧ (A : Set ℕ).Pairwise fun a b ↦ n < Nat.lcm a b

/-- The integers `1 ≤ m ≤ n` which are not divisible by any element of `A`. -/
def uncovered (n : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun m ↦ ∀ a ∈ A, ¬ a ∣ m

/-- Multiples of `a` in `{1, …, n}`. -/
def multiples (n a : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (a ∣ ·)

lemma IsLcmFree.mem_Icc {n : ℕ} {A : Finset ℕ} (hA : IsLcmFree n A) {a : ℕ} (ha : a ∈ A) :
    1 ≤ a ∧ a ≤ n :=
  Finset.mem_Icc.mp (hA.1 ha)

lemma IsLcmFree.pos {n : ℕ} {A : Finset ℕ} (hA : IsLcmFree n A) {a : ℕ} (ha : a ∈ A) :
    0 < a :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (hA.mem_Icc ha).1

lemma IsLcmFree.le {n : ℕ} {A : Finset ℕ} (hA : IsLcmFree n A) {a : ℕ} (ha : a ∈ A) :
    a ≤ n :=
  (hA.mem_Icc ha).2

lemma IsLcmFree.lcm_gt {n : ℕ} {A : Finset ℕ} (hA : IsLcmFree n A) {a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) : n < Nat.lcm a b :=
  hA.2 ha hb hab

lemma IsLcmFree.not_dvd {n : ℕ} {A : Finset ℕ} (hA : IsLcmFree n A) {a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) : ¬ a ∣ b := by
  intro hdvd
  have hlcm : Nat.lcm a b = b := Nat.lcm_eq_right hdvd
  have hgt : n < b := hlcm ▸ hA.lcm_gt ha hb hab
  exact Nat.not_lt.mpr (hA.le hb) hgt

lemma IsLcmFree.multiples_disjoint {n : ℕ} {A : Finset ℕ} (hA : IsLcmFree n A) {a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    Disjoint (multiples n a) (multiples n b) := by
  rw [Finset.disjoint_left]
  intro m hma hmb
  rw [multiples, Finset.mem_filter, Finset.mem_Icc] at hma hmb
  have hlcm_dvd : Nat.lcm a b ∣ m := Nat.lcm_dvd hma.2 hmb.2
  have hlcm_le : Nat.lcm a b ≤ m := Nat.le_of_dvd (Nat.lt_of_lt_of_le Nat.zero_lt_one hma.1.1) hlcm_dvd
  have hgt : n < Nat.lcm a b := hA.lcm_gt ha hb hab
  omega

/-- Master weight-packing inequality: any nonnegative weight on `{1, …, n}` whose sum over
multiples of `a` is at least `1/a` for all `a ∈ A` upper-bounds `∑ a ∈ A, 1/a`. -/
theorem IsLcmFree.sum_le_sum_weight {n : ℕ} {A : Finset ℕ} (hA : IsLcmFree n A)
    (w : ℕ → ℝ) (hw : ∀ m ∈ Finset.Icc 1 n, 0 ≤ w m)
    (hcov : ∀ a ∈ A, (1 : ℝ) / a ≤ ∑ m ∈ multiples n a, w m) :
    ∑ a ∈ A, (1 : ℝ) / a ≤ ∑ m ∈ Finset.Icc 1 n, w m := by
  calc ∑ a ∈ A, (1 : ℝ) / a
      ≤ ∑ a ∈ A, ∑ m ∈ multiples n a, w m := Finset.sum_le_sum hcov
    _ = ∑ m ∈ A.biUnion (multiples n), w m :=
        (Finset.sum_biUnion (fun a ha b hb hab ↦ hA.multiples_disjoint ha hb hab)).symm
    _ ≤ ∑ m ∈ Finset.Icc 1 n, w m := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro m hm
          rcases Finset.mem_biUnion.mp hm with ⟨a, _, hm'⟩
          exact (Finset.mem_filter.mp hm').1
        · intro m hm _
          exact hw m hm

/-- Integer-scaled finite dual weight certificate verifier (pure `ℕ` inequalities). -/
theorem IsLcmFree.sum_le_of_nat_dual {n D : ℕ} {A : Finset ℕ} (hA : IsLcmFree n A)
    (h1 : 1 ∉ A) (hD : 0 < D) (W : ℕ → ℕ)
    (hcov : ∀ a ∈ Finset.Icc 2 n, D ≤ a * ∑ m ∈ multiples n a, W m) :
    ∑ a ∈ A, (1 : ℝ) / a ≤ (∑ m ∈ Finset.Icc 1 n, W m : ℕ) / (D : ℝ) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hmain := hA.sum_le_sum_weight (fun m ↦ (W m : ℝ) / (D : ℝ))
    (fun m _ ↦ div_nonneg (Nat.cast_nonneg _) hD_pos.le)
    (by
      intro a ha
      have ha_icc := hA.mem_Icc ha
      have ha2 : 2 ≤ a := by
        have hne : a ≠ 1 := fun h ↦ h1 (h ▸ ha)
        omega
      have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcov_a : (D : ℝ) ≤ (a : ℝ) * ∑ m ∈ multiples n a, (W m : ℝ) := by
        have hnat := hcov a (Finset.mem_Icc.mpr ⟨ha2, ha_icc.2⟩)
        have hcast : ((D : ℕ) : ℝ) ≤ ((a * ∑ m ∈ multiples n a, W m : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat
        simpa [Nat.cast_mul, Nat.cast_sum] using hcast
      rw [← Finset.sum_div, div_le_div_iff₀ ha_pos hD_pos, one_mul]
      linarith)
  rw [← Finset.sum_div, ← Nat.cast_sum] at hmain
  exact hmain

/-- If `1 ∈ A` and `A` is LCM-free, then `A = {1}` and its reciprocal sum is `1`. -/
theorem IsLcmFree.one_mem_eq {n : ℕ} {A : Finset ℕ} (hA : IsLcmFree n A) (h1 : 1 ∈ A) :
    A = {1} ∧ ∑ a ∈ A, (1 : ℝ) / a = 1 := by
  have hAeq : A = {1} := by
    ext b
    simp only [Finset.mem_singleton]
    constructor
    · intro hb
      by_contra hne
      have hdvd : 1 ∣ b := one_dvd b
      exact hA.not_dvd h1 hb (Ne.symm hne) hdvd
    · intro hb
      exact hb ▸ h1
  refine ⟨hAeq, ?_⟩
  rw [hAeq]
  norm_num

lemma IsLcmFree.one_not_mem_of_sum_gt_one {n : ℕ} {A : Finset ℕ} (hA : IsLcmFree n A)
    (hsum : 1 < ∑ a ∈ A, (1 : ℝ) / a) : 1 ∉ A := by
  intro h1
  linarith [(hA.one_mem_eq h1).2]

end Erdos542Proof

end
