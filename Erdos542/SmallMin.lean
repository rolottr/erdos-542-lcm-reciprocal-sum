module

public import Erdos542.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Erdos542Proof

/-!
# Unconditional structural classification for small minimum elements

We prove, unconditionally for all `n : ℕ` and all LCM-free `A : Finset ℕ`:
- `case_two_mem`: `2 ∈ A → 1 < ∑ a ∈ A, 1/a → n = 5 ∧ A = {2, 3, 5}`
- `case_three_mem`: `3 ∈ A → 2 ∉ A → 1 < ∑ a ∈ A, 1/a → n = 11 ∧ A = {3, 4, 5, 7, 11}`
- `case_four_mem`: `4 ∈ A → 2 ∉ A → 3 ∉ A → ∑ a ∈ A, 1/a < 1`

All asymptotic tails use pure elementary telescoping from `Real.log_le_sub_one_of_pos` and
`Real.exp_one_gt_d9`; all finite small-`n` checks use integer-rounded pure `ℕ` `decide`
(zero `native_decide`).
-/

lemma inv_le_log_sub {m : ℕ} (hm : 2 ≤ m) :
    (1 : ℝ) / m ≤ Real.log m - Real.log ((m : ℝ) - 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
  rw [Real.log_div hm1_pos.ne' hm_pos.ne'] at h
  have hsub : ((m : ℝ) - 1) / (m : ℝ) - 1 = -(1 / (m : ℝ)) := by
    field_simp
    ring
  linarith

lemma sum_Icc_sub_telescope (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, (f (k + 1) - f k) = f (b + 1) - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    ring

lemma inv_odd_le_half_log_sub {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ) / (2 * k + 1 : ℕ) ≤
      (1 / 2 : ℝ) * (Real.log (2 * (k + 1) - 1 : ℕ) - Real.log (2 * k - 1 : ℕ)) := by
  have h1 := inv_le_log_sub (m := 2 * k) (by omega)
  have h2 := inv_le_log_sub (m := 2 * k + 1) (by omega)
  have hle : (1 : ℝ) / (2 * k + 1 : ℕ) ≤ (1 : ℝ) / (2 * k : ℕ) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (show 2 * k ≤ 2 * k + 1 by omega)
  have hc1 : ((2 * k : ℕ) : ℝ) - 1 = ((2 * k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hc2 : ((2 * k + 1 : ℕ) : ℝ) - 1 = ((2 * k : ℕ) : ℝ) := by
    push_cast; ring
  have hc3 : (2 * (k + 1) - 1 : ℕ) = 2 * k + 1 := by omega
  rw [hc1] at h1
  rw [hc2] at h2
  rw [hc3]
  linarith

lemma sum_inv_odd_Icc_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, (1 : ℝ) / (2 * k + 1 : ℕ) ≤
      (1 / 2 : ℝ) * (Real.log (2 * b + 1 : ℕ) - Real.log (2 * a - 1 : ℕ)) := by
  calc ∑ k ∈ Finset.Icc a b, (1 : ℝ) / (2 * k + 1 : ℕ)
      ≤ ∑ k ∈ Finset.Icc a b,
          (1 / 2 : ℝ) * (Real.log (2 * (k + 1) - 1 : ℕ) - Real.log (2 * k - 1 : ℕ)) :=
        Finset.sum_le_sum fun k hk ↦ inv_odd_le_half_log_sub (by have := (Finset.mem_Icc.mp hk).1; omega)
    _ = (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc a b,
          (Real.log (2 * (k + 1) - 1 : ℕ) - Real.log (2 * k - 1 : ℕ)) := by
        rw [← Finset.mul_sum]
    _ = (1 / 2 : ℝ) * (Real.log (2 * (b + 1) - 1 : ℕ) - Real.log (2 * a - 1 : ℕ)) := by
        rw [sum_Icc_sub_telescope (fun k ↦ Real.log (2 * k - 1 : ℕ)) hab]
    _ = (1 / 2 : ℝ) * (Real.log (2 * b + 1 : ℕ) - Real.log (2 * a - 1 : ℕ)) := by
        have : 2 * (b + 1) - 1 = 2 * b + 1 := by omega
        rw [this]

lemma inv_not_dvd3_pair_le {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ) / (3 * k + 1 : ℕ) + (1 : ℝ) / (3 * k + 2 : ℕ) ≤
      (2 / 3 : ℝ) * (Real.log (3 * (k + 1) - 1 : ℕ) - Real.log (3 * k - 1 : ℕ)) := by
  have h0 := inv_le_log_sub (m := 3 * k) (by omega)
  have h1 := inv_le_log_sub (m := 3 * k + 1) (by omega)
  have h2 := inv_le_log_sub (m := 3 * k + 2) (by omega)
  have hle1 : (1 : ℝ) / (3 * k + 1 : ℕ) ≤ (1 : ℝ) / (3 * k : ℕ) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (show 3 * k ≤ 3 * k + 1 by omega)
  have hle2 : (1 : ℝ) / (3 * k + 2 : ℕ) ≤ (1 : ℝ) / (3 * k : ℕ) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (show 3 * k ≤ 3 * k + 2 by omega)
  have hc0 : ((3 * k : ℕ) : ℝ) - 1 = ((3 * k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hc1 : ((3 * k + 1 : ℕ) : ℝ) - 1 = ((3 * k : ℕ) : ℝ) := by push_cast; ring
  have hc2 : ((3 * k + 2 : ℕ) : ℝ) - 1 = ((3 * k + 1 : ℕ) : ℝ) := by push_cast; ring
  have hc3 : (3 * (k + 1) - 1 : ℕ) = 3 * k + 2 := by omega
  rw [hc0] at h0; rw [hc1] at h1; rw [hc2] at h2; rw [hc3]
  linarith

lemma sum_inv_not_dvd3_Icc_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, ((1 : ℝ) / (3 * k + 1 : ℕ) + (1 : ℝ) / (3 * k + 2 : ℕ)) ≤
      (2 / 3 : ℝ) * (Real.log (3 * b + 2 : ℕ) - Real.log (3 * a - 1 : ℕ)) := by
  calc ∑ k ∈ Finset.Icc a b, ((1 : ℝ) / (3 * k + 1 : ℕ) + (1 : ℝ) / (3 * k + 2 : ℕ))
      ≤ ∑ k ∈ Finset.Icc a b,
          (2 / 3 : ℝ) * (Real.log (3 * (k + 1) - 1 : ℕ) - Real.log (3 * k - 1 : ℕ)) :=
        Finset.sum_le_sum fun k hk ↦ inv_not_dvd3_pair_le (by have := (Finset.mem_Icc.mp hk).1; omega)
    _ = (2 / 3 : ℝ) * ∑ k ∈ Finset.Icc a b,
          (Real.log (3 * (k + 1) - 1 : ℕ) - Real.log (3 * k - 1 : ℕ)) := by
        rw [← Finset.mul_sum]
    _ = (2 / 3 : ℝ) * (Real.log (3 * (b + 1) - 1 : ℕ) - Real.log (3 * a - 1 : ℕ)) := by
        rw [sum_Icc_sub_telescope (fun k ↦ Real.log (3 * k - 1 : ℕ)) hab]
    _ = (2 / 3 : ℝ) * (Real.log (3 * b + 2 : ℕ) - Real.log (3 * a - 1 : ℕ)) := by
        have : 3 * (b + 1) - 1 = 3 * b + 2 := by omega
        rw [this]

/-- Tail-friendly `ℕ` sum over `Ioc L R` for fast kernel `decide` (avoids `Multiset`/`Quot` overhead). -/
def natSumFrom (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | a, k + 1 => f a + natSumFrom f (a + 1) k

lemma natSumFrom_eq_sum_Ico (f : ℕ → ℕ) (a k : ℕ) :
    natSumFrom f a k = ∑ m ∈ Finset.Ico a (a + k), f m := by
  induction k generalizing a with
  | zero => simp [natSumFrom]
  | succ k ih =>
    rw [natSumFrom, ih (a + 1)]
    have hmem : a ∈ Finset.Ico a (a + (k + 1)) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have herase : (Finset.Ico a (a + (k + 1))).erase a = Finset.Ico (a + 1) (a + 1 + k) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_Ico]
      omega
    rw [← Finset.add_sum_erase _ _ hmem, herase]

lemma sum_Ioc_filter_eq_natSumFrom (L R : ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) :
    ∑ m ∈ (Finset.Ioc L R).filter (fun m ↦ p m = true), f m =
      natSumFrom (fun m ↦ if p m then f m else 0) (L + 1) (R - L) := by
  rw [natSumFrom_eq_sum_Ico]
  have hico : Finset.Ico (L + 1) (L + 1 + (R - L)) = Finset.Ioc L R := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  rw [hico, Finset.sum_filter]

def allNatFrom (p : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | a, k + 1 => p a && allNatFrom p (a + 1) k

lemma allNatFrom_true {p : ℕ → Bool} {a k : ℕ} (h : allNatFrom p a k = true) :
    ∀ n, a ≤ n → n < a + k → p n = true := by
  induction k generalizing a with
  | zero => intro n h1 h2; omega
  | succ k ih =>
    simp only [allNatFrom, Bool.and_eq_true] at h
    intro n h1 h2
    by_cases heq : n = a
    · exact heq ▸ h.1
    · exact ih h.2 n (by omega) (by omega)

/-- Pure `ℕ` upper-bound rounding helper: `1 / m ≤ (B / m + 1) / B` for `m ≥ 1, B ≥ 1`. -/
lemma inv_le_div_ceil (B m : ℕ) (hB : 0 < B) (hm : 0 < m) :
    (1 : ℝ) / (m : ℝ) ≤ ((B / m + 1 : ℕ) : ℝ) / (B : ℝ) := by
  have hB' : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [div_le_div_iff₀ hm' hB', one_mul]
  have hnat : B ≤ m * (B / m + 1) := (Nat.lt_mul_div_succ B hm).le
  have hcast : ((B : ℕ) : ℝ) ≤ ((m * (B / m + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
  simpa [Nat.cast_mul, mul_comm] using hcast

lemma sum_inv_le_nat_round {S : Finset ℕ} (hpos : ∀ m ∈ S, 0 < m) {B : ℕ} (hB : 0 < B) :
    ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ≤ ((∑ m ∈ S, (B / m + 1) : ℕ) : ℝ) / (B : ℝ) := by
  calc ∑ m ∈ S, (1 : ℝ) / (m : ℝ)
      ≤ ∑ m ∈ S, ((B / m + 1 : ℕ) : ℝ) / (B : ℝ) :=
        Finset.sum_le_sum fun m hm ↦ inv_le_div_ceil B m hB (hpos m hm)
    _ = ((∑ m ∈ S, (B / m + 1) : ℕ) : ℝ) / (B : ℝ) := by
        rw [← Finset.sum_div, Nat.cast_sum]

/-- Bound odd elements in `Ioc L R` via telescoping when `L ≥ 2`. -/
lemma sum_inv_odd_Ioc_le {L R : ℕ} (hL : 2 ≤ L) (hLR : L ≤ R) :
    ∑ m ∈ (Finset.Ioc L R).filter (fun m ↦ m % 2 = 1), (1 : ℝ) / (m : ℝ) ≤
      (1 / 2 : ℝ) * (Real.log (2 * (R / 2) + 1 : ℕ) - Real.log (2 * ((L + 1) / 2) - 1 : ℕ)) := by
  let S : Finset ℕ := (Finset.Icc ((L + 1) / 2) (R / 2)).image (fun k ↦ 2 * k + 1)
  have hsub : (Finset.Ioc L R).filter (fun m ↦ m % 2 = 1) ⊆ S := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Ioc] at hm
    rw [Finset.mem_image]
    refine ⟨m / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  calc ∑ m ∈ (Finset.Ioc L R).filter (fun m ↦ m % 2 = 1), (1 : ℝ) / (m : ℝ)
      ≤ ∑ m ∈ S, (1 : ℝ) / (m : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    _ = ∑ k ∈ Finset.Icc ((L + 1) / 2) (R / 2), (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_image (f := fun m : ℕ ↦ (1 : ℝ) / (m : ℝ))]
        intro x _ y _ hxy
        dsimp at hxy
        omega
    _ ≤ (1 / 2 : ℝ) * (Real.log (2 * (R / 2) + 1 : ℕ) - Real.log (2 * ((L + 1) / 2) - 1 : ℕ)) := by
        by_cases hle : (L + 1) / 2 ≤ R / 2
        · exact sum_inv_odd_Icc_le (by omega) hle
        · have hempty : Finset.Icc ((L + 1) / 2) (R / 2) = ∅ :=
            Finset.Icc_eq_empty (by omega)
          rw [hempty, Finset.sum_empty]
          have hlog : Real.log (2 * ((L + 1) / 2) - 1 : ℕ) ≤ Real.log (2 * (R / 2) + 1 : ℕ) := by
            apply Real.log_le_log (by exact_mod_cast (show 0 < 2 * ((L + 1) / 2) - 1 by omega))
            exact_mod_cast (show 2 * ((L + 1) / 2) - 1 ≤ 2 * (R / 2) + 1 by omega)
          linarith

/-- Bound `3 ∤ m` elements in `Ioc L R` via telescoping when `L ≥ 3`. -/
lemma sum_inv_not_dvd3_Ioc_le {L R : ℕ} (hL : 3 ≤ L) (hLR : L ≤ R) :
    ∑ m ∈ (Finset.Ioc L R).filter (fun m ↦ m % 3 ≠ 0), (1 : ℝ) / (m : ℝ) ≤
      (2 / 3 : ℝ) * (Real.log (3 * (R / 3) + 2 : ℕ) - Real.log (3 * ((L + 1) / 3) - 1 : ℕ)) := by
  let S1 := (Finset.Icc ((L + 1) / 3) (R / 3)).image (fun k ↦ 3 * k + 1)
  let S2 := (Finset.Icc ((L + 1) / 3) (R / 3)).image (fun k ↦ 3 * k + 2)
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨k1, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨k2, _, h⟩
    omega
  have hsub : (Finset.Ioc L R).filter (fun m ↦ m % 3 ≠ 0) ⊆ S1 ∪ S2 := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Ioc] at hm
    rw [Finset.mem_union]
    by_cases h1 : m % 3 = 1
    · left; exact Finset.mem_image.mpr ⟨m / 3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · right; exact Finset.mem_image.mpr ⟨m / 3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hsum_union : ∑ m ∈ S1 ∪ S2, (1 : ℝ) / (m : ℝ) =
      ∑ k ∈ Finset.Icc ((L + 1) / 3) (R / 3),
        ((1 : ℝ) / (3 * k + 1 : ℕ) + (1 : ℝ) / (3 * k + 2 : ℕ)) := by
    rw [Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h ↦ by omega),
        Finset.sum_image (fun x _ y _ h ↦ by omega), Finset.sum_add_distrib]
  calc ∑ m ∈ (Finset.Ioc L R).filter (fun m ↦ m % 3 ≠ 0), (1 : ℝ) / (m : ℝ)
      ≤ ∑ m ∈ S1 ∪ S2, (1 : ℝ) / (m : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    _ = ∑ k ∈ Finset.Icc ((L + 1) / 3) (R / 3),
          ((1 : ℝ) / (3 * k + 1 : ℕ) + (1 : ℝ) / (3 * k + 2 : ℕ)) := hsum_union
    _ ≤ (2 / 3 : ℝ) * (Real.log (3 * (R / 3) + 2 : ℕ) - Real.log (3 * ((L + 1) / 3) - 1 : ℕ)) := by
        by_cases hle : (L + 1) / 3 ≤ R / 3
        · exact sum_inv_not_dvd3_Icc_le (by omega) hle
        · have hempty : Finset.Icc ((L + 1) / 3) (R / 3) = ∅ :=
            Finset.Icc_eq_empty (by omega)
          rw [hempty, Finset.sum_empty]
          have hlog : Real.log (3 * ((L + 1) / 3) - 1 : ℕ) ≤ Real.log (3 * (R / 3) + 2 : ℕ) := by
            apply Real.log_le_log (by exact_mod_cast (show 0 < 3 * ((L + 1) / 3) - 1 by omega))
            exact_mod_cast (show 3 * ((L + 1) / 3) - 1 ≤ 3 * (R / 3) + 2 by omega)
          linarith

/-! ### Case 1: `2 ∈ A` forces `n = 5 ∧ A = {2, 3, 5}` -/

lemma case2_small_check :
    ∀ n ∈ Finset.Icc 2 25, n ≠ 5 →
      ∑ m ∈ (Finset.Ioc (n / 2) n).filter (fun m ↦ m % 2 = 1), (10000 / m + 1) < 5000 := by
  decide

theorem case_two_mem {n : ℕ} {A : Finset ℕ} (hA : IsLcmFree n A) (h2 : 2 ∈ A)
    (hsum : 1 < ∑ a ∈ A, (1 : ℝ) / a) : n = 5 ∧ A = {2, 3, 5} := by
  have hn2 : 2 ≤ n := hA.le h2
  have hsub : A.erase 2 ⊆ (Finset.Ioc (n / 2) n).filter (fun m ↦ m % 2 = 1) := by
    intro a ha
    rw [Finset.mem_erase] at ha
    have ha_le : a ≤ n := hA.le ha.2
    have hnotdvd : ¬ 2 ∣ a := hA.not_dvd h2 ha.2 (Ne.symm ha.1)
    have hodd : a % 2 = 1 := by omega
    have hcop : Nat.Coprime 2 a :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnotdvd
    have hlcm : Nat.lcm 2 a = 2 * a := Nat.Coprime.lcm_eq_mul hcop
    have hgt : n < 2 * a := hlcm ▸ hA.lcm_gt h2 ha.2 (Ne.symm ha.1)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, ha_le⟩, hodd⟩
  have hsum_erase : (1 / 2 : ℝ) < ∑ a ∈ A.erase 2, (1 : ℝ) / a := by
    have hsplit := Finset.add_sum_erase A (fun a : ℕ ↦ (1 : ℝ) / a) h2
    simp only [one_div] at hsplit hsum ⊢
    norm_num at hsplit
    linarith
  have hsum_odd : (1 / 2 : ℝ) <
      ∑ m ∈ (Finset.Ioc (n / 2) n).filter (fun m ↦ m % 2 = 1), (1 : ℝ) / (m : ℝ) :=
    lt_of_lt_of_le hsum_erase (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity))
  have hn_eq : n = 5 := by
    by_contra hne5
    by_cases hle25 : n ≤ 25
    · have hnat := case2_small_check n (Finset.mem_Icc.mpr ⟨hn2, hle25⟩) hne5
      have hround := sum_inv_le_nat_round
        (S := (Finset.Ioc (n / 2) n).filter (fun m ↦ m % 2 = 1))
        (fun m hm ↦ by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1; omega)
        (B := 10000) (by norm_num)
      have hcast : ((∑ m ∈ (Finset.Ioc (n / 2) n).filter (fun m ↦ m % 2 = 1),
          (10000 / m + 1) : ℕ) : ℝ) < 5000 := by exact_mod_cast hnat
      linarith
    · push Not at hle25
      have htel := sum_inv_odd_Ioc_le (L := n / 2) (R := n) (by omega) (by omega)
      have hnum_le : (2 * (n / 2) + 1 : ℕ) ≤ n + 1 := by omega
      have hden_ge : n - 5 ≤ 2 * (2 * ((n / 2 + 1) / 2) - 1) := by omega
      have hnum_pos : (0 : ℝ) < (2 * (n / 2) + 1 : ℕ) := by
        exact_mod_cast (Nat.succ_pos (2 * (n / 2)))
      have hden_pos : (0 : ℝ) < (2 * ((n / 2 + 1) / 2) - 1 : ℕ) := by
        exact_mod_cast (show 0 < 2 * ((n / 2 + 1) / 2) - 1 by omega)
      have hlog_lt : Real.log (2 * (n / 2) + 1 : ℕ) - Real.log (2 * ((n / 2 + 1) / 2) - 1 : ℕ) < 1 := by
        rw [← Real.log_div hnum_pos.ne' hden_pos.ne']
        rw [Real.log_lt_iff_lt_exp (div_pos hnum_pos hden_pos)]
        rw [div_lt_iff₀ hden_pos]
        have hexp : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h1 : ((2 * (n / 2) + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hnum_le
        have h2' : ((n - 5 : ℕ) : ℝ) ≤ 2 * ((2 * ((n / 2 + 1) / 2) - 1 : ℕ) : ℝ) := by
          have hc : ((n - 5 : ℕ) : ℝ) ≤ ((2 * (2 * ((n / 2 + 1) / 2) - 1) : ℕ) : ℝ) :=
            Nat.cast_le.mpr hden_ge
          push_cast at hc
          linarith
        have h3' : ((n - 5 : ℕ) : ℝ) = (n : ℝ) - 5 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hn_r : (26 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle25
        nlinarith
      linarith
  refine ⟨hn_eq, ?_⟩
  subst hn_eq
  have hsub5 : A.erase 2 ⊆ {3, 5} := by
    have heq : (Finset.Ioc (5 / 2) 5).filter (fun m ↦ m % 2 = 1) = {3, 5} := by decide
    exact heq ▸ hsub
  have h3 : 3 ∈ A.erase 2 := by
    by_contra h3
    have hle : A.erase 2 ⊆ {5} := by
      intro x hx
      have := hsub5 hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl
      · exact absurd hx h3
      · rfl
    have h5s : ∑ a ∈ A.erase 2, (1 : ℝ) / a ≤ ∑ a ∈ ({5} : Finset ℕ), (1 : ℝ) / a :=
      Finset.sum_le_sum_of_subset_of_nonneg hle (fun _ _ _ ↦ by positivity)
    simp only [one_div] at h5s hsum_erase
    norm_num at h5s
    linarith
  have h5 : 5 ∈ A.erase 2 := by
    by_contra h5
    have hle : A.erase 2 ⊆ {3} := by
      intro x hx
      have := hsub5 hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl
      · rfl
      · exact absurd hx h5
    have h3s : ∑ a ∈ A.erase 2, (1 : ℝ) / a ≤ ∑ a ∈ ({3} : Finset ℕ), (1 : ℝ) / a :=
      Finset.sum_le_sum_of_subset_of_nonneg hle (fun _ _ _ ↦ by positivity)
    simp only [one_div] at h3s hsum_erase
    norm_num at h3s
    linarith
  have herase_eq : A.erase 2 = {3, 5} := by
    apply Finset.Subset.antisymm hsub5
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  rw [← Finset.insert_erase h2, herase_eq]

/-! ### Case 2: `3 ∈ A ∧ 2 ∉ A` forces `n = 11 ∧ A = {3, 4, 5, 7, 11}` -/

def case3Check (n : ℕ) : Bool :=
  (n == 11) ||
    ((100000 / 3 + 1) +
      natSumFrom (fun b ↦ if decide (4 ≤ b ∧ b % 3 ≠ 0) then 100000 / (2 * b) + 1 else 0)
        (n / 3 + 1) (n / 2 - n / 3) +
      natSumFrom (fun m ↦ if decide (4 ≤ m ∧ m % 3 ≠ 0) then 100000 / m + 1 else 0)
        (n / 2 + 1) (n - n / 2) < 100000)

lemma case3_small_check_b01 : allNatFrom case3Check 3 10 = true := by decide
lemma case3_small_check_b02 : allNatFrom case3Check 13 10 = true := by decide
lemma case3_small_check_b03 : allNatFrom case3Check 23 10 = true := by decide
lemma case3_small_check_b04 : allNatFrom case3Check 33 10 = true := by decide
lemma case3_small_check_b05 : allNatFrom case3Check 43 10 = true := by decide
lemma case3_small_check_b06 : allNatFrom case3Check 53 10 = true := by decide
lemma case3_small_check_b07 : allNatFrom case3Check 63 10 = true := by decide
lemma case3_small_check_b08 : allNatFrom case3Check 73 10 = true := by decide
lemma case3_small_check_b09 : allNatFrom case3Check 83 10 = true := by decide
lemma case3_small_check_b10 : allNatFrom case3Check 93 10 = true := by decide
lemma case3_small_check_b11 : allNatFrom case3Check 103 10 = true := by decide
lemma case3_small_check_b12 : allNatFrom case3Check 113 10 = true := by decide
lemma case3_small_check_b13 : allNatFrom case3Check 123 10 = true := by decide
lemma case3_small_check_b14 : allNatFrom case3Check 133 10 = true := by decide
lemma case3_small_check_b15 : allNatFrom case3Check 143 10 = true := by decide
lemma case3_small_check_b16 : allNatFrom case3Check 153 10 = true := by decide

lemma case3_small_check_all (n : ℕ) (hlo : 3 ≤ n) (hhi : n ≤ 162) :
    case3Check n = true := by
  by_cases h1 : n < 13
  · exact allNatFrom_true case3_small_check_b01 n hlo h1
  · by_cases h2 : n < 23
    · exact allNatFrom_true case3_small_check_b02 n (by omega) h2
    · by_cases h3 : n < 33
      · exact allNatFrom_true case3_small_check_b03 n (by omega) h3
      · by_cases h4 : n < 43
        · exact allNatFrom_true case3_small_check_b04 n (by omega) h4
        · by_cases h5 : n < 53
          · exact allNatFrom_true case3_small_check_b05 n (by omega) h5
          · by_cases h6 : n < 63
            · exact allNatFrom_true case3_small_check_b06 n (by omega) h6
            · by_cases h7 : n < 73
              · exact allNatFrom_true case3_small_check_b07 n (by omega) h7
              · by_cases h8 : n < 83
                · exact allNatFrom_true case3_small_check_b08 n (by omega) h8
                · by_cases h9 : n < 93
                  · exact allNatFrom_true case3_small_check_b09 n (by omega) h9
                  · by_cases h10 : n < 103
                    · exact allNatFrom_true case3_small_check_b10 n (by omega) h10
                    · by_cases h11 : n < 113
                      · exact allNatFrom_true case3_small_check_b11 n (by omega) h11
                      · by_cases h12 : n < 123
                        · exact allNatFrom_true case3_small_check_b12 n (by omega) h12
                        · by_cases h13 : n < 133
                          · exact allNatFrom_true case3_small_check_b13 n (by omega) h13
                          · by_cases h14 : n < 143
                            · exact allNatFrom_true case3_small_check_b14 n (by omega) h14
                            · by_cases h15 : n < 153
                              · exact allNatFrom_true case3_small_check_b15 n (by omega) h15
                              · exact allNatFrom_true case3_small_check_b16 n (by omega) (by omega)

lemma case3_small_check :
    ∀ n ∈ Finset.Icc 3 162, n ≠ 11 →
      (100000 / 3 + 1) +
        (∑ b ∈ (Finset.Ioc (n / 3) (n / 2)).filter (fun m ↦ 4 ≤ m ∧ m % 3 ≠ 0), (100000 / (2 * b) + 1)) +
        (∑ m ∈ (Finset.Ioc (n / 2) n).filter (fun m ↦ 4 ≤ m ∧ m % 3 ≠ 0), (100000 / m + 1)) < 100000 := by
  intro n hn hne11
  rw [Finset.mem_Icc] at hn
  have hchk : case3Check n = true := case3_small_check_all n hn.1 hn.2
  simp only [case3Check, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  have hlt := hchk.resolve_left hne11
  have hs2 : ∑ b ∈ (Finset.Ioc (n / 3) (n / 2)).filter (fun m ↦ 4 ≤ m ∧ m % 3 ≠ 0), (100000 / (2 * b) + 1) =
      natSumFrom (fun b ↦ if decide (4 ≤ b ∧ b % 3 ≠ 0) then 100000 / (2 * b) + 1 else 0)
        (n / 3 + 1) (n / 2 - n / 3) := by
    simpa [decide_eq_true_eq] using
      sum_Ioc_filter_eq_natSumFrom (n / 3) (n / 2) (fun m ↦ decide (4 ≤ m ∧ m % 3 ≠ 0)) (fun b ↦ 100000 / (2 * b) + 1)
  have hs1 : ∑ m ∈ (Finset.Ioc (n / 2) n).filter (fun m ↦ 4 ≤ m ∧ m % 3 ≠ 0), (100000 / m + 1) =
      natSumFrom (fun m ↦ if decide (4 ≤ m ∧ m % 3 ≠ 0) then 100000 / m + 1 else 0)
        (n / 2 + 1) (n - n / 2) := by
    simpa [decide_eq_true_eq] using
      sum_Ioc_filter_eq_natSumFrom (n / 2) n (fun m ↦ decide (4 ≤ m ∧ m % 3 ≠ 0)) (fun m ↦ 100000 / m + 1)
  rw [hs2, hs1]
  simpa [decide_eq_true_eq] using hlt

lemma case_three_n_eq_eleven {n : ℕ} {A : Finset ℕ} (hA : IsLcmFree n A) (h3 : 3 ∈ A)
    (h2 : 2 ∉ A) (hsum : 1 < ∑ a ∈ A, (1 : ℝ) / a) : n = 11 := by
  have hn3 : 3 ≤ n := hA.le h3
  have h1 : 1 ∉ A := hA.one_not_mem_of_sum_gt_one hsum
  have hA_erase_prop : ∀ a ∈ A.erase 3, n / 3 < a ∧ a ≤ n ∧ 4 ≤ a ∧ a % 3 ≠ 0 := by
    intro a ha
    rw [Finset.mem_erase] at ha
    have ha_icc := hA.mem_Icc ha.2
    have hne1 : a ≠ 1 := fun h ↦ h1 (h ▸ ha.2)
    have hne2 : a ≠ 2 := fun h ↦ h2 (h ▸ ha.2)
    have hnotdvd : ¬ 3 ∣ a := hA.not_dvd h3 ha.2 (Ne.symm ha.1)
    have hmod : a % 3 ≠ 0 := by omega
    have hcop : Nat.Coprime 3 a :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnotdvd
    have hlcm : Nat.lcm 3 a = 3 * a := Nat.Coprime.lcm_eq_mul hcop
    have hgt : n < 3 * a := hlcm ▸ hA.lcm_gt h3 ha.2 (Ne.symm ha.1)
    exact ⟨by omega, ha_icc.2, by omega, hmod⟩
  -- Split `A.erase 3` into `A2 = (A.erase 3) ∩ (n/3, n/2]` and `A1 = (A.erase 3) ∩ (n/2, n]`
  let A2 := (A.erase 3).filter (fun a ↦ a ≤ n / 2)
  let A1 := (A.erase 3).filter (fun a ↦ ¬ a ≤ n / 2)
  let S2 := (Finset.Ioc (n / 3) (n / 2)).filter (fun m ↦ 4 ≤ m ∧ m % 3 ≠ 0)
  let S1 := (Finset.Ioc (n / 2) n).filter (fun m ↦ 4 ≤ m ∧ m % 3 ≠ 0)
  have hA2_sub : A2 ⊆ S2 := by
    intro a ha
    rw [Finset.mem_filter] at ha
    have hp := hA_erase_prop a ha.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp.1, ha.2⟩, hp.2.2.1, hp.2.2.2⟩
  have hA1_sub : A1 ⊆ S1 := by
    intro a ha
    rw [Finset.mem_filter] at ha
    have hp := hA_erase_prop a ha.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hp.2.1⟩, hp.2.2.1, hp.2.2.2⟩
  -- `b ↦ 2 * b` maps `A2` into `S1 \ A1`
  have himg_sub : A2.image (fun b ↦ 2 * b) ⊆ S1 := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨b, hb, rfl⟩
    have hbS2 := hA2_sub hb
    rw [Finset.mem_filter, Finset.mem_Ioc] at hbS2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega, by omega⟩
  have himg_disj : Disjoint A1 (A2.image (fun b ↦ 2 * b)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rcases Finset.mem_image.mp hm2 with ⟨b, hb2, rfl⟩
    have hmA : 2 * b ∈ A := (Finset.mem_erase.mp (Finset.mem_filter.mp hm1).1).2
    have hbA : b ∈ A := (Finset.mem_erase.mp (Finset.mem_filter.mp hb2).1).2
    have hbpos : 0 < b := hA.pos hbA
    have hne : b ≠ 2 * b := by omega
    exact hA.not_dvd hbA hmA hne (dvd_mul_left b 2)
  have hsum_A1_img :
      ∑ a ∈ A1, (1 : ℝ) / a + ∑ b ∈ A2, (1 : ℝ) / (2 * b : ℕ) ≤ ∑ m ∈ S1, (1 : ℝ) / (m : ℝ) := by
    have himg_sum : ∑ m ∈ A2.image (fun b : ℕ ↦ 2 * b), (1 : ℝ) / (m : ℕ) =
        ∑ b ∈ A2, (1 : ℝ) / (2 * b : ℕ) :=
      Finset.sum_image (f := fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) (fun x _ y _ h ↦ by omega)
    rw [← himg_sum, ← Finset.sum_union himg_disj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hA1_sub himg_sub)
      (fun _ _ _ ↦ by positivity)
  have hsum_bound :
      ∑ a ∈ A, (1 : ℝ) / a ≤
        (1 : ℝ) / 3 + (∑ b ∈ S2, (1 : ℝ) / (2 * b : ℕ)) + ∑ m ∈ S1, (1 : ℝ) / (m : ℝ) := by
    have hsplitA : ∑ a ∈ A, (1 : ℝ) / a = (1 : ℝ) / 3 + ∑ a ∈ A.erase 3, (1 : ℝ) / a := by
      have := Finset.add_sum_erase A (fun a : ℕ ↦ (1 : ℝ) / a) h3
      simp only [one_div] at this ⊢
      norm_num at this ⊢
      linarith
    have hsplit12 : ∑ a ∈ A.erase 3, (1 : ℝ) / a =
        ∑ a ∈ A2, (1 : ℝ) / a + ∑ a ∈ A1, (1 : ℝ) / a :=
      (Finset.sum_filter_add_sum_filter_not (A.erase 3) (fun a ↦ a ≤ n / 2) _).symm
    have hA2_half : ∑ b ∈ A2, (1 : ℝ) / b = 2 * ∑ b ∈ A2, (1 : ℝ) / (2 * b : ℕ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      push_cast
      ring
    have hA2_le_S2 : ∑ b ∈ A2, (1 : ℝ) / (2 * b : ℕ) ≤ ∑ b ∈ S2, (1 : ℝ) / (2 * b : ℕ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hA2_sub (fun _ _ _ ↦ by positivity)
    linarith
  have hn_eq : n = 11 := by
    by_contra hne11
    by_cases hle160 : n ≤ 162
    · have hnat := case3_small_check n (Finset.mem_Icc.mpr ⟨hn3, hle160⟩) hne11
      have hr3 : (1 : ℝ) / 3 ≤ ((100000 / 3 + 1 : ℕ) : ℝ) / 100000 :=
        inv_le_div_ceil 100000 3 (by norm_num) (by norm_num)
      have hr2 : ∑ b ∈ S2, (1 : ℝ) / (2 * b : ℕ) ≤
          ((∑ b ∈ S2, (100000 / (2 * b) + 1) : ℕ) : ℝ) / 100000 := by
        calc ∑ b ∈ S2, (1 : ℝ) / (2 * b : ℕ)
            ≤ ∑ b ∈ S2, ((100000 / (2 * b) + 1 : ℕ) : ℝ) / 100000 :=
              Finset.sum_le_sum fun b hb ↦ inv_le_div_ceil 100000 (2 * b) (by norm_num)
                (by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1).1; omega)
          _ = ((∑ b ∈ S2, (100000 / (2 * b) + 1) : ℕ) : ℝ) / 100000 := by
              rw [← Finset.sum_div, Nat.cast_sum]
      have hr1 : ∑ m ∈ S1, (1 : ℝ) / (m : ℝ) ≤
          ((∑ m ∈ S1, (100000 / m + 1) : ℕ) : ℝ) / 100000 :=
        sum_inv_le_nat_round
          (fun m hm ↦ by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1; omega)
          (by norm_num)
      have hcast : (((100000 / 3 + 1) +
          (∑ b ∈ S2, (100000 / (2 * b) + 1)) +
          (∑ m ∈ S1, (100000 / m + 1)) : ℕ) : ℝ) < 100000 := by exact_mod_cast hnat
      rw [Nat.cast_add, Nat.cast_add] at hcast
      linarith
    · push Not at hle160
      have hS2_eq : ∑ b ∈ S2, (1 : ℝ) / (2 * b : ℕ) = (1 / 2 : ℝ) * ∑ b ∈ S2, (1 : ℝ) / (b : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        push_cast; ring
      have htel2 : ∑ b ∈ S2, (1 : ℝ) / (b : ℝ) ≤
          (2 / 3 : ℝ) * (Real.log (3 * ((n / 2) / 3) + 2 : ℕ) - Real.log (3 * ((n / 3 + 1) / 3) - 1 : ℕ)) :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg
          (fun m hm ↦ by
            rw [Finset.mem_filter] at hm ⊢; exact ⟨hm.1, hm.2.2⟩)
          (fun _ _ _ ↦ by positivity))
          (sum_inv_not_dvd3_Ioc_le (L := n / 3) (R := n / 2) (by omega) (by omega))
      have htel1 : ∑ m ∈ S1, (1 : ℝ) / (m : ℝ) ≤
          (2 / 3 : ℝ) * (Real.log (3 * (n / 3) + 2 : ℕ) - Real.log (3 * ((n / 2 + 1) / 3) - 1 : ℕ)) :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg
          (fun m hm ↦ by
            rw [Finset.mem_filter] at hm ⊢; exact ⟨hm.1, hm.2.2⟩)
          (fun _ _ _ ↦ by positivity))
          (sum_inv_not_dvd3_Ioc_le (L := n / 2) (R := n) (by omega) (by omega))
      -- Combine logs: (1/3) * log(R2/L2) + (2/3) * log(R1/L1) = (1/3) * log((R2/L2) * (R1/L1)^2) < 2/3
      set R2 : ℕ := 3 * ((n / 2) / 3) + 2
      set L2 : ℕ := 3 * ((n / 3 + 1) / 3) - 1
      set R1 : ℕ := 3 * (n / 3) + 2
      set L1 : ℕ := 3 * ((n / 2 + 1) / 3) - 1
      have hL2_pos : (0 : ℝ) < (L2 : ℝ) := by exact_mod_cast (show 0 < L2 by omega)
      have hL1_pos : (0 : ℝ) < (L1 : ℝ) := by exact_mod_cast (show 0 < L1 by omega)
      have hR2_pos : (0 : ℝ) < (R2 : ℝ) := by exact_mod_cast (show 0 < R2 by omega)
      have hR1_pos : (0 : ℝ) < (R1 : ℝ) := by exact_mod_cast (show 0 < R1 by omega)
      have hprod_lt : ((R2 : ℝ) / (L2 : ℝ)) * ((R1 : ℝ) / (L1 : ℝ)) ^ 2 < Real.exp 2 := by
        have hR2_le : (R2 : ℝ) ≤ (n : ℝ) / 2 + 2 := by
          have : 2 * R2 ≤ n + 4 := by omega
          have : ((2 * R2 : ℕ) : ℝ) ≤ ((n + 4 : ℕ) : ℝ) := Nat.cast_le.mpr this
          push_cast at this; linarith
        have hL2_ge : ((n : ℝ) - 11) / 3 ≤ (L2 : ℝ) := by
          have : n - 11 ≤ 3 * L2 := by omega
          have : ((n - 11 : ℕ) : ℝ) ≤ ((3 * L2 : ℕ) : ℝ) := Nat.cast_le.mpr this
          rw [Nat.cast_sub (by omega)] at this; push_cast at this; linarith
        have hR1_le : (R1 : ℝ) ≤ (n : ℝ) + 2 := by
          have : R1 ≤ n + 2 := by omega
          exact_mod_cast this
        have hL1_ge : ((n : ℝ) - 7) / 2 ≤ (L1 : ℝ) := by
          have : n - 7 ≤ 2 * L1 := by omega
          have : ((n - 7 : ℕ) : ℝ) ≤ ((2 * L1 : ℕ) : ℝ) := Nat.cast_le.mpr this
          rw [Nat.cast_sub (by omega)] at this; push_cast at this; linarith
        have hexp2 : (7.3875 : ℝ) < Real.exp 2 := by
          have h1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
            rw [← Real.exp_add]; norm_num
          nlinarith
        have hn_r : (163 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle160
        have hden1 : (0 : ℝ) < (n : ℝ) - 11 := by linarith
        have hden2 : (0 : ℝ) < (n : ℝ) - 7 := by linarith
        have hfrac1 : (R2 : ℝ) / (L2 : ℝ) ≤ (3 * ((n : ℝ) + 4)) / (2 * ((n : ℝ) - 11)) := by
          rw [div_le_div_iff₀ hL2_pos (by positivity)]
          nlinarith
        have hfrac2 : (R1 : ℝ) / (L1 : ℝ) ≤ (2 * ((n : ℝ) + 2)) / ((n : ℝ) - 7) := by
          rw [div_le_div_iff₀ hL1_pos hden2]
          nlinarith
        have hfrac2_sq : ((R1 : ℝ) / (L1 : ℝ)) ^ 2 ≤ ((2 * ((n : ℝ) + 2)) / ((n : ℝ) - 7)) ^ 2 := by
          nlinarith [div_nonneg hR1_pos.le hL1_pos.le]
        have hcomb : ((R2 : ℝ) / (L2 : ℝ)) * ((R1 : ℝ) / (L1 : ℝ)) ^ 2 ≤
            ((3 * ((n : ℝ) + 4)) / (2 * ((n : ℝ) - 11))) * ((2 * ((n : ℝ) + 2)) / ((n : ℝ) - 7)) ^ 2 :=
          mul_le_mul hfrac1 hfrac2_sq (sq_nonneg _) (by positivity)
        have hpoly : ((3 * ((n : ℝ) + 4)) / (2 * ((n : ℝ) - 11))) *
            ((2 * ((n : ℝ) + 2)) / ((n : ℝ) - 7)) ^ 2 < 7.3875 := by
          rw [div_pow, div_mul_div_comm, div_lt_iff₀ (by positivity)]
          set t : ℝ := (n : ℝ) - 163
          have ht : 0 ≤ t := by linarith
          have hn_eq_t : (n : ℝ) = t + 163 := by ring
          rw [hn_eq_t]
          have hdiff :
              7.3875 * (2 * (t + 163 - 11) * (t + 163 - 7) ^ 2) -
                3 * (t + 163 + 4) * (2 * (t + 163 + 2)) ^ 2 =
              2.775 * t ^ 3 + 891.6 * t ^ 2 + 72234 * t + 94888.8 := by ring
          have hpos : (0 : ℝ) < 2.775 * t ^ 3 + 891.6 * t ^ 2 + 72234 * t + 94888.8 := by
            positivity
          linarith
        linarith
      have hlog_comb :
          (Real.log R2 - Real.log L2) + 2 * (Real.log R1 - Real.log L1) < 2 := by
        have hl1 : Real.log R2 - Real.log L2 = Real.log ((R2 : ℝ) / (L2 : ℝ)) :=
          (Real.log_div hR2_pos.ne' hL2_pos.ne').symm
        have hl2 : 2 * (Real.log R1 - Real.log L1) = Real.log (((R1 : ℝ) / (L1 : ℝ)) ^ 2) := by
          rw [← Real.log_div hR1_pos.ne' hL1_pos.ne', Real.log_pow]; ring
        rw [hl1, hl2, ← Real.log_mul (div_pos hR2_pos hL2_pos).ne' (pow_pos (div_pos hR1_pos hL1_pos) 2).ne']
        exact (Real.log_lt_iff_lt_exp (mul_pos (div_pos hR2_pos hL2_pos) (pow_pos (div_pos hR1_pos hL1_pos) 2))).mpr hprod_lt
      linarith
  exact hn_eq

lemma case_three_eleven_set {A : Finset ℕ} (hA : IsLcmFree 11 A) (h3 : 3 ∈ A)
    (h2 : 2 ∉ A) (hsum : 1 < ∑ a ∈ A, (1 : ℝ) / a) : A = {3, 4, 5, 7, 11} := by
  have h1 : 1 ∉ A := hA.one_not_mem_of_sum_gt_one hsum
  have hA_erase_sub : A.erase 3 ⊆ {4, 5, 7, 8, 10, 11} := by
    intro a ha
    rw [Finset.mem_erase] at ha
    have ha_icc := hA.mem_Icc ha.2
    have hne1 : a ≠ 1 := fun h ↦ h1 (h ▸ ha.2)
    have hne2 : a ≠ 2 := fun h ↦ h2 (h ▸ ha.2)
    have hnotdvd : ¬ 3 ∣ a := hA.not_dvd h3 ha.2 (Ne.symm ha.1)
    have hmod : a % 3 ≠ 0 := by omega
    have hcop : Nat.Coprime 3 a :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnotdvd
    have hlcm : Nat.lcm 3 a = 3 * a := Nat.Coprime.lcm_eq_mul hcop
    have hgt : 11 < 3 * a := hlcm ▸ hA.lcm_gt h3 ha.2 (Ne.symm ha.1)
    have : a ∈ (Finset.Ioc 3 11).filter (fun m ↦ m % 3 ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, ha_icc.2⟩, hmod⟩
    have hdec : (Finset.Ioc 3 11).filter (fun m ↦ m % 3 ≠ 0) = {4, 5, 7, 8, 10, 11} := by decide
    exact hdec ▸ this
  -- Note `4` and `8` cannot both be in `A`, and `5` and `10` cannot both be in `A`
  have h48 : ¬ (4 ∈ A.erase 3 ∧ 8 ∈ A.erase 3) := by
    rintro ⟨h4, h8⟩
    exact hA.not_dvd (Finset.mem_erase.mp h4).2 (Finset.mem_erase.mp h8).2 (by norm_num) (by norm_num)
  have h510 : ¬ (5 ∈ A.erase 3 ∧ 10 ∈ A.erase 3) := by
    rintro ⟨h5, h10⟩
    exact hA.not_dvd (Finset.mem_erase.mp h5).2 (Finset.mem_erase.mp h10).2 (by norm_num) (by norm_num)
  -- Show `4, 5, 7, 11` must all be in `A.erase 3` (and hence `8, 10 ∉ A.erase 3`)
  have hsplit3' : (2 / 3 : ℝ) < ∑ a ∈ A.erase 3, ((a : ℝ))⁻¹ := by
    have h1 := Finset.add_sum_erase A (fun a : ℕ ↦ (1 : ℝ) / a) h3
    simp only [one_div] at h1 hsum
    norm_num at h1
    linarith
  have h4_mem : 4 ∈ A.erase 3 := by
    by_contra h4
    have hsub' : A.erase 3 ⊆ {5, 7, 8, 10, 11} := by
      intro x hx
      have := hA_erase_sub hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | hrest
      · exact absurd hx h4
      · exact hrest
    -- Even better: `5` and `10` cannot both be in `A.erase 3`, so sum <= 1/5 + 1/7 + 1/8 + 1/11 < 2/3
    have hle : ∑ a ∈ A.erase 3, ((a : ℝ))⁻¹ ≤
        (1 : ℝ) / 5 + 1 / 7 + 1 / 8 + 1 / 11 := by
      by_cases h5 : 5 ∈ A.erase 3
      · have h10 : 10 ∉ A.erase 3 := fun h10 ↦ h510 ⟨h5, h10⟩
        have hsub'' : A.erase 3 ⊆ {5, 7, 8, 11} := by
          intro x hx; have := hsub' hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl | rfl
          · left; rfl
          · right; left; rfl
          · right; right; left; rfl
          · exact absurd hx h10
          · right; right; right; rfl
        have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub'' (f := fun a : ℕ ↦ (1 : ℝ) / a)
          (fun _ _ _ ↦ by positivity)
        norm_num at hs; linarith
      · have hsub'' : A.erase 3 ⊆ {7, 8, 10, 11} := by
          intro x hx; have := hsub' hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | hrest
          · exact absurd hx h5
          · exact hrest
        have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub'' (f := fun a : ℕ ↦ (1 : ℝ) / a)
          (fun _ _ _ ↦ by positivity)
        norm_num at hs; linarith
    norm_num at hle; linarith [hsplit3']
  have h8_nmem : 8 ∉ A.erase 3 := fun h8 ↦ h48 ⟨h4_mem, h8⟩
  have h5_mem : 5 ∈ A.erase 3 := by
    by_contra h5
    have hsub' : A.erase 3 ⊆ {4, 7, 10, 11} := by
      intro x hx; have := hA_erase_sub hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · left; rfl
      · exact absurd hx h5
      · right; left; rfl
      · exact absurd hx h8_nmem
      · right; right; left; rfl
      · right; right; right; rfl
    have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub' (f := fun a : ℕ ↦ (1 : ℝ) / a)
      (fun _ _ _ ↦ by positivity)
    norm_num at hs; linarith [hsplit3']
  have h10_nmem : 10 ∉ A.erase 3 := fun h10 ↦ h510 ⟨h5_mem, h10⟩
  have hsub45711 : A.erase 3 ⊆ {4, 5, 7, 11} := by
    intro x hx; have := hA_erase_sub hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · left; rfl
    · right; left; rfl
    · right; right; left; rfl
    · exact absurd hx h8_nmem
    · exact absurd hx h10_nmem
    · right; right; right; rfl
  have h7_mem : 7 ∈ A.erase 3 := by
    by_contra h7
    have hsub' : A.erase 3 ⊆ {4, 5, 11} := by
      intro x hx; have := hsub45711 hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl | rfl
      · left; rfl
      · right; left; rfl
      · exact absurd hx h7
      · right; right; rfl
    have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub' (f := fun a : ℕ ↦ (1 : ℝ) / a)
      (fun _ _ _ ↦ by positivity)
    norm_num at hs; linarith [hsplit3']
  have h11_mem : 11 ∈ A.erase 3 := by
    by_contra h11
    have hsub' : A.erase 3 ⊆ {4, 5, 7} := by
      intro x hx; have := hsub45711 hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl | rfl
      · left; rfl
      · right; left; rfl
      · right; right; rfl
      · exact absurd hx h11
    have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub' (f := fun a : ℕ ↦ (1 : ℝ) / a)
      (fun _ _ _ ↦ by positivity)
    norm_num at hs; linarith [hsplit3']
  have herase_eq : A.erase 3 = {4, 5, 7, 11} := by
    apply Finset.Subset.antisymm hsub45711
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  rw [← Finset.insert_erase h3, herase_eq]

theorem case_three_mem {n : ℕ} {A : Finset ℕ} (hA : IsLcmFree n A) (h3 : 3 ∈ A) (h2 : 2 ∉ A)
    (hsum : 1 < ∑ a ∈ A, (1 : ℝ) / a) : n = 11 ∧ A = {3, 4, 5, 7, 11} := by
  have hn : n = 11 := case_three_n_eq_eleven hA h3 h2 hsum
  subst hn
  exact ⟨rfl, case_three_eleven_set hA h3 h2 hsum⟩

/-! ### Case 3: `4 ∈ A ∧ 2 ∉ A ∧ 3 ∉ A` forces `∑ a ∈ A, 1/a < 1` -/

def oddPart4 (a : ℕ) : ℕ :=
  if a % 2 = 0 then a / 2 else a

def case4Check (n : ℕ) : Bool :=
  (100000 / 4 + 1) +
    natSumFrom
      (fun r ↦ if decide (r % 2 = 1 ∧ ¬ (r % 3 = 0 ∧ 5 ≤ r / 3 ∧ n / 4 < r / 3 ∧ r / 3 ≤ n / 3))
        then (if r = 3 then 100000 / 6 + 1 else 100000 / r + 1) else 0)
      (n / 4 + 1) (n - n / 4) < 100000

lemma case4_small_check_1 : allNatFrom case4Check 4 16 = true := by decide
lemma case4_small_check_2 : allNatFrom case4Check 20 16 = true := by decide
lemma case4_small_check_3 : allNatFrom case4Check 36 16 = true := by decide
lemma case4_small_check_4 : allNatFrom case4Check 52 15 = true := by decide
lemma case4_small_check_5 : allNatFrom case4Check 67 15 = true := by decide
lemma case4_small_check_6 : allNatFrom case4Check 82 14 = true := by decide

lemma case4_small_check_all (n : ℕ) (hlo : 4 ≤ n) (hhi : n ≤ 95) :
    case4Check n = true := by
  by_cases h1 : n < 20
  · exact allNatFrom_true case4_small_check_1 n hlo h1
  · by_cases h2 : n < 36
    · exact allNatFrom_true case4_small_check_2 n (by omega) h2
    · by_cases h3 : n < 52
      · exact allNatFrom_true case4_small_check_3 n (by omega) h3
      · by_cases h4 : n < 67
        · exact allNatFrom_true case4_small_check_4 n (by omega) h4
        · by_cases h5 : n < 82
          · exact allNatFrom_true case4_small_check_5 n (by omega) h5
          · exact allNatFrom_true case4_small_check_6 n (by omega) (by omega)

lemma case4_small_check :
    ∀ n ∈ Finset.Icc 4 95,
      (100000 / 4 + 1) +
        (∑ r ∈ ((Finset.Ioc (n / 4) n).filter (fun r ↦ r % 2 = 1)).filter
            (fun r ↦ ¬ (r % 3 = 0 ∧ 5 ≤ r / 3 ∧ n / 4 < r / 3 ∧ r / 3 ≤ n / 3)),
          if r = 3 then (100000 / 6 + 1) else (100000 / r + 1)) < 100000 := by
  intro n hn
  rw [Finset.mem_Icc] at hn
  have hchk := case4_small_check_all n hn.1 hn.2
  simp only [case4Check, decide_eq_true_eq] at hchk
  have hfilt : ((Finset.Ioc (n / 4) n).filter (fun r ↦ r % 2 = 1)).filter
      (fun r ↦ ¬ (r % 3 = 0 ∧ 5 ≤ r / 3 ∧ n / 4 < r / 3 ∧ r / 3 ≤ n / 3)) =
      (Finset.Ioc (n / 4) n).filter
        (fun r ↦ r % 2 = 1 ∧ ¬ (r % 3 = 0 ∧ 5 ≤ r / 3 ∧ n / 4 < r / 3 ∧ r / 3 ≤ n / 3)) := by
    rw [Finset.filter_filter]
  rw [hfilt]
  have hs := sum_Ioc_filter_eq_natSumFrom (n / 4) n
    (fun r ↦ decide (r % 2 = 1 ∧ ¬ (r % 3 = 0 ∧ 5 ≤ r / 3 ∧ n / 4 < r / 3 ∧ r / 3 ≤ n / 3)))
    (fun r ↦ if r = 3 then 100000 / 6 + 1 else 100000 / r + 1)
  simp only [decide_eq_true_eq] at hs
  rw [hs]
  exact hchk

theorem case_four_mem {n : ℕ} {A : Finset ℕ} (hA : IsLcmFree n A) (h4 : 4 ∈ A)
    (h3 : 3 ∉ A) : ∑ a ∈ A, (1 : ℝ) / a < 1 := by
  have hn4 : 4 ≤ n := hA.le h4
  -- Every `a ∈ A.erase 4` has `4 ∤ a`, so `oddPart4 a` is odd, lies in `(n/4, n]`, and `a ≥ oddPart4 a`
  have ha_prop : ∀ a ∈ A.erase 4,
      n / 4 < oddPart4 a ∧ oddPart4 a ≤ n ∧ oddPart4 a % 2 = 1 ∧
        (a = oddPart4 a ∨ a = 2 * oddPart4 a) := by
    intro a ha
    rw [Finset.mem_erase] at ha
    have ha_le : a ≤ n := hA.le ha.2
    have hnot4 : ¬ 4 ∣ a := hA.not_dvd h4 ha.2 (Ne.symm ha.1)
    have hnot4_mod : a % 4 ≠ 0 := fun h ↦ hnot4 (Nat.dvd_of_mod_eq_zero h)
    by_cases heven : a % 2 = 0
    · have hodd : (a / 2) % 2 = 1 := by omega
      have h2ndvd : ¬ 2 ∣ (a / 2) := fun h ↦ by
        have := Nat.mod_eq_zero_of_dvd h; omega
      have hgcd : Nat.gcd 4 a = 2 := by
        have ha2 : a = 2 * (a / 2) := by omega
        have h4eq : (4 : ℕ) = 2 * 2 := by norm_num
        rw [ha2, h4eq, Nat.gcd_mul_left]
        have : Nat.gcd 2 (a / 2) = 1 :=
          (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2ndvd
        omega
      have hlcm : Nat.lcm 4 a = 2 * a := by
        have hmul := Nat.gcd_mul_lcm 4 a
        rw [hgcd] at hmul
        omega
      have hgt : n < 2 * a := hlcm ▸ hA.lcm_gt h4 ha.2 (Ne.symm ha.1)
      have hodd_a : oddPart4 a = a / 2 := by simp [oddPart4, heven]
      rw [hodd_a]
      exact ⟨by omega, by omega, hodd, Or.inr (by omega)⟩
    · have hodd : a % 2 = 1 := by omega
      have h2ndvd : ¬ 2 ∣ a := fun h ↦ by
        have := Nat.mod_eq_zero_of_dvd h; omega
      have hcop : Nat.Coprime 4 a := by
        have hcop2 : Nat.Coprime 2 a :=
          (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2ndvd
        simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hcop2.pow_left 2
      have hlcm : Nat.lcm 4 a = 4 * a := Nat.Coprime.lcm_eq_mul hcop
      have hgt : n < 4 * a := hlcm ▸ hA.lcm_gt h4 ha.2 (Ne.symm ha.1)
      have hodd_a : oddPart4 a = a := by simp [oddPart4, heven]
      rw [hodd_a]
      exact ⟨by omega, ha_le, hodd, Or.inl rfl⟩
  -- `oddPart4` is injective on `A.erase 4`
  have hinj : Set.InjOn oddPart4 (A.erase 4 : Set ℕ) := by
    intro a ha b hb hab
    have hpa := (ha_prop a ha).2.2.2
    have hpb := (ha_prop b hb).2.2.2
    rw [hab] at hpa
    have hrpos : 0 < oddPart4 b := by have := (ha_prop b hb).1; omega
    rcases hpa with ha_eq | ha_eq <;> rcases hpb with hb_eq | hb_eq
    · omega
    · exfalso
      have hne : a ≠ b := by omega
      have hdvd : a ∣ b := ⟨2, by omega⟩
      exact hA.not_dvd (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp hb).2 hne hdvd
    · exfalso
      have hne : b ≠ a := by omega
      have hdvd : b ∣ a := ⟨2, by omega⟩
      exact hA.not_dvd (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp ha).2 hne hdvd
    · omega
  let Rset := (Finset.Ioc (n / 4) n).filter (fun r ↦ r % 2 = 1)
  have himg_sub : (A.erase 4).image oddPart4 ⊆ Rset := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨a, ha, rfl⟩
    have hp := ha_prop a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp.1, hp.2.1⟩, hp.2.2.1⟩
  have hsplit4 : ∑ a ∈ A, (1 : ℝ) / a = (1 : ℝ) / 4 + ∑ a ∈ A.erase 4, (1 : ℝ) / a := by
    have := Finset.add_sum_erase A (fun a : ℕ ↦ (1 : ℝ) / a) h4
    simp only [one_div] at this ⊢
    norm_num at this ⊢
    linarith
  by_cases hle95 : n ≤ 95
  · -- Sharper bound for small `n ≤ 95`: pair each odd `r0 ∈ (n/4, n/3]` with `r0 ≥ 5` with `3 * r0`
    let isExcl : ℕ → Prop := fun r ↦ r % 3 = 0 ∧ 5 ≤ r / 3 ∧ n / 4 < r / 3 ∧ r / 3 ≤ n / 3
    let Keep := Rset.filter (fun r ↦ ¬ isExcl r)
    let g : ℕ → ℕ := fun a ↦ if isExcl (oddPart4 a) then oddPart4 a / 3 else oddPart4 a
    have hg_maps : ∀ a ∈ A.erase 4, g a ∈ Keep := by
      intro a ha
      have hp := ha_prop a ha
      have hr : oddPart4 a ∈ Rset :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp.1, hp.2.1⟩, hp.2.2.1⟩
      by_cases hex : isExcl (oddPart4 a)
      · have hga : g a = oddPart4 a / 3 := by simp [g, hex]
        rw [hga]
        simp only [Keep, Finset.mem_filter, Rset, Finset.mem_Ioc]
        refine ⟨⟨⟨hex.2.2.1, by omega⟩, by omega⟩, ?_⟩
        intro hex2
        have h1 := hex.2.2.2
        have h2 := hex2.2.2.1
        omega
      · have hga : g a = oddPart4 a := by simp [g, hex]
        rw [hga]
        exact Finset.mem_filter.mpr ⟨hr, hex⟩
    have hfiber_le : ∀ r ∈ Keep,
        ∑ a ∈ (A.erase 4).filter (fun a ↦ g a = r), (1 : ℝ) / a ≤
          if r = 3 then (1 : ℝ) / 6 else (1 : ℝ) / r := by
      intro r hr
      have hr_pos : 0 < r := by
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1
        omega
      have hr_nExcl : ¬ isExcl r := (Finset.mem_filter.mp hr).2
      let F := (A.erase 4).filter (fun a ↦ g a = r)
      let F1 := F.filter (fun a ↦ oddPart4 a = r)
      let F2 := F.filter (fun a ↦ oddPart4 a ≠ r)
      have hF_split : ∑ a ∈ F, (1 : ℝ) / a = ∑ a ∈ F1, (1 : ℝ) / a + ∑ a ∈ F2, (1 : ℝ) / a :=
        (Finset.sum_filter_add_sum_filter_not F (fun a ↦ oddPart4 a = r) _).symm
      have hF1_card : F1.card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro a ha b hb
        have ha' := Finset.mem_filter.mp ha
        have hb' := Finset.mem_filter.mp hb
        exact hinj (Finset.mem_filter.mp ha'.1).1 (Finset.mem_filter.mp hb'.1).1 (ha'.2.trans hb'.2.symm)
      have hF2_prop : ∀ a ∈ F2, oddPart4 a = 3 * r ∧ isExcl (oddPart4 a) := by
        intro a ha
        have ha' := Finset.mem_filter.mp ha
        have hga : g a = r := (Finset.mem_filter.mp ha'.1).2
        have hne : oddPart4 a ≠ r := ha'.2
        by_cases hex : isExcl (oddPart4 a)
        · simp only [g, hex, ↓reduceIte] at hga
          have hmod3 := hex.1
          exact ⟨by omega, hex⟩
        · simp only [g, hex, ↓reduceIte] at hga
          exact absurd hga hne
      have hF2_card : F2.card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro a ha b hb
        exact hinj (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
          (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
          ((hF2_prop a ha).1.trans (hF2_prop b hb).1.symm)
      split_ifs with hr3
      · subst hr3
        have hF2_empty : F2 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro a ha
          have hp2 := hF2_prop a ha
          have hge5 := hp2.2.2.1
          omega
        rw [hF_split, hF2_empty, Finset.sum_empty, add_zero]
        by_cases hF1_em : F1 = ∅
        · rw [hF1_em, Finset.sum_empty]; norm_num
        · rcases Finset.card_eq_one.mp (le_antisymm hF1_card (Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hF1_em))) with ⟨a, hF1_eq⟩
          have ha_mem : a ∈ F1 := hF1_eq ▸ Finset.mem_singleton_self a
          have ha_er : a ∈ A.erase 4 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha_mem).1).1
          have hodd3 : oddPart4 a = 3 := (Finset.mem_filter.mp ha_mem).2
          have ha_cases := (ha_prop a ha_er).2.2.2
          rw [hodd3] at ha_cases
          have ha6 : a = 6 := by
            rcases ha_cases with h | h
            · exact absurd (h ▸ (Finset.mem_erase.mp ha_er).2) h3
            · omega
          rw [hF1_eq, Finset.sum_singleton, ha6]; norm_num
      · rw [hF_split]
        by_cases hF2_em : F2 = ∅
        · rw [hF2_em, Finset.sum_empty, add_zero]
          by_cases hF1_em : F1 = ∅
          · rw [hF1_em, Finset.sum_empty]; positivity
          · rcases Finset.card_eq_one.mp (le_antisymm hF1_card (Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hF1_em))) with ⟨a, hF1_eq⟩
            have ha_mem : a ∈ F1 := hF1_eq ▸ Finset.mem_singleton_self a
            have ha_er : a ∈ A.erase 4 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha_mem).1).1
            have hoddr : oddPart4 a = r := (Finset.mem_filter.mp ha_mem).2
            have hle : r ≤ a := by rcases (ha_prop a ha_er).2.2.2 with h | h <;> omega
            rw [hF1_eq, Finset.sum_singleton]
            exact one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr hle)
        · rcases Finset.card_eq_one.mp (le_antisymm hF2_card (Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hF2_em))) with ⟨a2, hF2_eq⟩
          have ha2_mem : a2 ∈ F2 := hF2_eq ▸ Finset.mem_singleton_self a2
          have ha2_er : a2 ∈ A.erase 4 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha2_mem).1).1
          have ha2_odd : oddPart4 a2 = 3 * r := (hF2_prop a2 ha2_mem).1
          have ha2_ge : 3 * r ≤ a2 := by rcases (ha_prop a2 ha2_er).2.2.2 with h | h <;> omega
          have h2_le : (1 : ℝ) / a2 ≤ (1 : ℝ) / (3 * r : ℕ) :=
            one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr ha2_ge)
          by_cases hF1_em : F1 = ∅
          · rw [hF1_em, Finset.sum_empty, zero_add, hF2_eq, Finset.sum_singleton]
            have h3r : (1 : ℝ) / (3 * r : ℕ) ≤ (1 : ℝ) / r :=
              one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show r ≤ 3 * r by omega))
            linarith
          · rcases Finset.card_eq_one.mp (le_antisymm hF1_card (Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hF1_em))) with ⟨a1, hF1_eq⟩
            have ha1_mem : a1 ∈ F1 := hF1_eq ▸ Finset.mem_singleton_self a1
            have ha1_er : a1 ∈ A.erase 4 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha1_mem).1).1
            have ha1_odd : oddPart4 a1 = r := (Finset.mem_filter.mp ha1_mem).2
            have ha1_eq2r : a1 = 2 * r := by
              rcases (ha_prop a1 ha1_er).2.2.2 with h | h
              · exfalso
                have ha1_r : a1 = r := ha1_odd ▸ h
                have hdvd : a1 ∣ a2 := by
                  rcases (ha_prop a2 ha2_er).2.2.2 with h2 | h2
                  · rw [ha1_r, h2, ha2_odd]; exact dvd_mul_left r 3
                  · rw [ha1_r, h2, ha2_odd]; exact ⟨6, by ring⟩
                have hne : a1 ≠ a2 := by omega
                exact hA.not_dvd (Finset.mem_erase.mp ha1_er).2 (Finset.mem_erase.mp ha2_er).2 hne hdvd
              · omega
            rw [hF1_eq, hF2_eq, Finset.sum_singleton, Finset.sum_singleton, ha1_eq2r]
            have hr_r : (0 : ℝ) < (r : ℝ) := by positivity
            have hcomb : (1 : ℝ) / (2 * r : ℕ) + (1 : ℝ) / (3 * r : ℕ) ≤ (1 : ℝ) / r := by
              push_cast
              have : (1 : ℝ) / (2 * r) + 1 / (3 * r) = (5 / 6) * (1 / r) := by field_simp; ring
              rw [this]
              have : (0 : ℝ) < 1 / (r : ℝ) := by positivity
              linarith
            linarith
    have hsum_er_le : ∑ a ∈ A.erase 4, (1 : ℝ) / a ≤
        ∑ r ∈ Keep, (if r = 3 then (1 : ℝ) / 6 else (1 : ℝ) / r) := by
      rw [← Finset.sum_fiberwise_of_maps_to hg_maps]
      exact Finset.sum_le_sum hfiber_le
    have hnat := case4_small_check n (Finset.mem_Icc.mpr ⟨hn4, hle95⟩)
    have hr4 : (1 : ℝ) / 4 ≤ ((100000 / 4 + 1 : ℕ) : ℝ) / 100000 :=
      inv_le_div_ceil 100000 4 (by norm_num) (by norm_num)
    have hrK : ∑ r ∈ Keep, (if r = 3 then (1 : ℝ) / 6 else (1 : ℝ) / r) ≤
        ((∑ r ∈ Keep, (if r = 3 then (100000 / 6 + 1) else (100000 / r + 1)) : ℕ) : ℝ) / 100000 := by
      calc ∑ r ∈ Keep, (if r = 3 then (1 : ℝ) / 6 else (1 : ℝ) / r)
          ≤ ∑ r ∈ Keep, ((if r = 3 then (100000 / 6 + 1) else (100000 / r + 1) : ℕ) : ℝ) / 100000 := by
            apply Finset.sum_le_sum
            intro r hr
            have hr_pos : 0 < r := by
              have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1
              omega
            split_ifs
            · exact inv_le_div_ceil 100000 6 (by norm_num) (by norm_num)
            · exact inv_le_div_ceil 100000 r (by norm_num) hr_pos
        _ = ((∑ r ∈ Keep, (if r = 3 then (100000 / 6 + 1) else (100000 / r + 1)) : ℕ) : ℝ) / 100000 := by
            rw [← Finset.sum_div, Nat.cast_sum]
    have hcast : (((100000 / 4 + 1) +
        (∑ r ∈ Keep, (if r = 3 then (100000 / 6 + 1) else (100000 / r + 1))) : ℕ) : ℝ) < 100000 := by
      exact_mod_cast hnat
    rw [Nat.cast_add] at hcast
    linarith
  · push Not at hle95
    have hsum_le_R : ∑ a ∈ A.erase 4, (1 : ℝ) / a ≤ ∑ r ∈ Rset, (1 : ℝ) / (r : ℝ) := by
      calc ∑ a ∈ A.erase 4, (1 : ℝ) / a
          ≤ ∑ a ∈ A.erase 4, (1 : ℝ) / (oddPart4 a : ℝ) := by
            apply Finset.sum_le_sum
            intro a ha
            have hp := ha_prop a ha
            have hle : oddPart4 a ≤ a := by rcases hp.2.2.2 with h | h <;> omega
            have hpos : (0 : ℝ) < (oddPart4 a : ℝ) := by exact_mod_cast (show 0 < oddPart4 a by omega)
            exact one_div_le_one_div_of_le hpos (Nat.cast_le.mpr hle)
        _ = ∑ r ∈ (A.erase 4).image oddPart4, (1 : ℝ) / (r : ℝ) :=
            (Finset.sum_image (f := fun r : ℕ ↦ (1 : ℝ) / (r : ℝ))
              (fun x hx y hy hxy ↦ hinj hx hy hxy)).symm
        _ ≤ ∑ r ∈ Rset, (1 : ℝ) / (r : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ ↦ by positivity)
    have htel := sum_inv_odd_Ioc_le (L := n / 4) (R := n) (by omega) (by omega)
    have hnum_le : (2 * (n / 2) + 1 : ℕ) ≤ n + 1 := by omega
    have hden_ge : n - 9 ≤ 4 * (2 * ((n / 4 + 1) / 2) - 1) := by omega
    have hnum_pos : (0 : ℝ) < (2 * (n / 2) + 1 : ℕ) := by
      exact_mod_cast (Nat.succ_pos (2 * (n / 2)))
    have hden_pos : (0 : ℝ) < (2 * ((n / 4 + 1) / 2) - 1 : ℕ) := by
      exact_mod_cast (show 0 < 2 * ((n / 4 + 1) / 2) - 1 by omega)
    have hlog_lt : Real.log (2 * (n / 2) + 1 : ℕ) - Real.log (2 * ((n / 4 + 1) / 2) - 1 : ℕ) < 3 / 2 := by
      rw [← Real.log_div hnum_pos.ne' hden_pos.ne']
      rw [Real.log_lt_iff_lt_exp (div_pos hnum_pos hden_pos)]
      have hsq : ((2 * (n / 2) + 1 : ℕ) : ℝ) ^ 2 / ((2 * ((n / 4 + 1) / 2) - 1 : ℕ) : ℝ) ^ 2 <
          Real.exp 3 := by
        rw [div_lt_iff₀ (sq_pos_of_pos hden_pos)]
        have hexp3 : (20.079 : ℝ) < Real.exp 3 := by
          have h1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h3e : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
            rw [← Real.exp_add, ← Real.exp_add]; norm_num
          nlinarith
        have h1 : ((2 * (n / 2) + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hnum_le
        have h2' : ((n : ℝ) - 9) / 4 ≤ ((2 * ((n / 4 + 1) / 2) - 1 : ℕ) : ℝ) := by
          have hcast : ((n - 9 : ℕ) : ℝ) ≤ ((4 * (2 * ((n / 4 + 1) / 2) - 1) : ℕ) : ℝ) :=
            Nat.cast_le.mpr hden_ge
          rw [Nat.cast_sub (by omega)] at hcast
          push_cast at hcast
          linarith
        have hn_r : (96 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle95
        nlinarith
      have hpow : (Real.exp (3 / 2)) ^ 2 = Real.exp 3 := by
        rw [← Real.exp_natCast_mul]; norm_num
      have hpos_lhs : 0 ≤ ((2 * (n / 2) + 1 : ℕ) : ℝ) / ((2 * ((n / 4 + 1) / 2) - 1 : ℕ) : ℝ) :=
        div_nonneg (by positivity) hden_pos.le
      nlinarith [div_pow ((2 * (n / 2) + 1 : ℕ) : ℝ) ((2 * ((n / 4 + 1) / 2) - 1 : ℕ) : ℝ) 2,
                 Real.exp_pos (3 / 2)]
    linarith

end Erdos542Proof

end
