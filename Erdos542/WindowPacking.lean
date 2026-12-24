module

public import Erdos542.SmallMin
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Window packing weights: eliminating `min A = 5` and `min A = 6`

Let `A` be LCM-free in `{1, …, n}` and let `q ∈ A` with `q ≤ 6`. For every other `a ∈ A` the least
common multiple `[q, a]` exceeds `n`, hence `n < 6 * a`, and `q ∤ k * a` for every `k ≤ n / a`
(otherwise `[q, a] ∣ k * a ≤ n`). The window weight `w(m) = α_{⌊n/m⌋} / m` on `(n/6, n]`, zero on
multiples of `q`, with `α = (1, 1/2, 1/6, 1/6, 0)`, therefore covers every constraint of
`A.erase q`: because `⌊n / (k * a)⌋ = ⌊⌊n/a⌋ / k⌋`, the coverage sum for `⌊n/a⌋ = j ≤ 5` equals
`(1/a) ∑_{k ≤ j} α_{⌊j/k⌋} / k`, which is `1/a` for `j ≤ 4` and `(31/30)/a` for `j = 5`.

The coefficients `α` are optimal for this window: they minimise `∑ α_i log((i+1)/i)` subject to the
coverage constraints above, with value `log 360 / 6 ≈ 0.98102` (exact check in
`tools/verify_window_packing.py`). The total mass splits into four harmonic layers. It is bounded
exactly (pure `ℕ` `decide`, binary-split sums `natSumBin` with base chunks of at most `64`
values) for `201 ≤ n ≤ 1000` and by elementary logarithm telescoping for
`n ≥ 1001`, giving `1/q + mass < 1` for every `q ∈ {2, …, 6}`.
-/

@[expose] public section

namespace Erdos542Proof

/-! ### The weight and its coverage -/

/-- Layer coefficients `α_j` of the window weight (`j = ⌊n/m⌋`). -/
noncomputable def winAlpha (j : ℕ) : ℝ :=
  if j = 1 then 1 else if j = 2 then 1 / 2 else if j = 3 ∨ j = 4 then 1 / 6 else 0

/-- Window packing weight attached to a distinguished element `q ∈ A`:
`α_{⌊n/m⌋} / m` on `(n/6, n]`, zero on multiples of `q` and outside the window. -/
noncomputable def winWeight (q n m : ℕ) : ℝ :=
  if n / 6 < m ∧ m ≤ n ∧ ¬ (m % q = 0) then winAlpha (n / m) / m else 0

lemma winAlpha_nonneg (j : ℕ) : 0 ≤ winAlpha j := by
  unfold winAlpha
  split_ifs <;> norm_num

lemma winAlpha_covers {j : ℕ} (h1 : 1 ≤ j) (h5 : j ≤ 5) :
    1 ≤ ∑ k ∈ Finset.Icc 1 j, winAlpha (j / k) / k := by
  rcases show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega with rfl | rfl | rfl | rfl | rfl
  · norm_num [winAlpha, Finset.Icc_self]
  · norm_num [winAlpha, Finset.sum_Icc_succ_top, Finset.Icc_self]
  · norm_num [winAlpha, Finset.sum_Icc_succ_top, Finset.Icc_self]
  · norm_num [winAlpha, Finset.sum_Icc_succ_top, Finset.Icc_self]
  · norm_num [winAlpha, Finset.sum_Icc_succ_top, Finset.Icc_self]

lemma winWeight_nonneg (q n m : ℕ) : 0 ≤ winWeight q n m := by
  unfold winWeight
  split_ifs
  · exact div_nonneg (winAlpha_nonneg _) (Nat.cast_nonneg _)
  · norm_num

/-- Coverage: the multiples of `a` carry at least `1 / a` of window weight. -/
lemma multiples_winWeight_ge (q n a : ℕ) (ha : 0 < a) (ha_le : a ≤ n)
    (hlt : n / 6 < a) (h5 : n / a ≤ 5)
    (hnd : ∀ k, 1 ≤ k → k ≤ n / a → ¬ q ∣ k * a) :
    (1 : ℝ) / a ≤ ∑ m ∈ multiples n a, winWeight q n m := by
  have hk1' : ∀ k : ℕ, 1 ≤ k → 0 < k := fun k hk => lt_of_lt_of_le Nat.zero_lt_one hk
  have hsub : (Finset.Icc 1 (n / a)).image (fun k => k * a) ⊆ multiples n a := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkj := (Finset.mem_Icc.mp hk).2
    have hka : k * a ≤ n := le_trans (Nat.mul_le_mul_right a hkj) (Nat.div_mul_le_self n a)
    rw [multiples, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨le_trans ha (Nat.le_mul_of_pos_left a (hk1' k hk1)), hka⟩, ?_⟩
    rw [Nat.mul_comm]
    exact dvd_mul_right a k
  have hterm : ∀ k ∈ Finset.Icc 1 (n / a), winWeight q n (k * a) = winAlpha ((n / a) / k) / (k * a) := by
    intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkj := (Finset.mem_Icc.mp hk).2
    have hka : k * a ≤ n := le_trans (Nat.mul_le_mul_right a hkj) (Nat.div_mul_le_self n a)
    have hlt' : n / 6 < k * a := lt_of_lt_of_le hlt (Nat.le_mul_of_pos_left a (hk1' k hk1))
    have hmod : ¬ ((k * a) % q = 0) := fun h => hnd k hk1 hkj (Nat.dvd_of_mod_eq_zero h)
    have hdiv : n / (k * a) = n / a / k := by rw [Nat.mul_comm, Nat.div_div_eq_div_mul]
    simp [winWeight, hlt', hka, hmod, hdiv]
  have e1 : ∑ m ∈ (Finset.Icc 1 (n / a)).image (fun k => k * a), winWeight q n m
      = ∑ k ∈ Finset.Icc 1 (n / a), winWeight q n (k * a) :=
    Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right ha h)
  have e2 : ∑ k ∈ Finset.Icc 1 (n / a), winWeight q n (k * a)
      = (∑ k ∈ Finset.Icc 1 (n / a), winAlpha ((n / a) / k) / k) / a := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hterm k hk]
    ring
  have hpos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hle : (∑ k ∈ Finset.Icc 1 (n / a), winWeight q n (k * a)) ≤
      ∑ m ∈ multiples n a, winWeight q n m :=
    e1 ▸ Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => winWeight_nonneg q n _)
  rw [e2] at hle
  exact (div_le_div_iff_of_pos_right hpos).mpr (winAlpha_covers (Nat.div_pos ha_le ha) h5) |>.trans hle

/-- If `q ∈ A` and `q ≤ 6`, the reciprocal sum of `A` is at most `1/q` plus the total window mass. -/
theorem sum_le_of_mem_window (q : ℕ) {n : ℕ} {A : Finset ℕ} (hA : IsLcmFree n A)
    (hq : q ∈ A) (hq6 : q ≤ 6) :
    ∑ a ∈ A, (1 : ℝ) / a ≤ (1 : ℝ) / q + ∑ m ∈ Finset.Icc 1 n, winWeight q n m := by
  have hA' : IsLcmFree n (A.erase q) :=
    ⟨fun x hx => hA.1 (Finset.erase_subset q A hx),
      hA.2.mono (Finset.coe_subset.mpr (Finset.erase_subset q A))⟩
  have hcov : ∀ a ∈ A.erase q, (1 : ℝ) / a ≤ ∑ m ∈ multiples n a, winWeight q n m := by
    intro a ha
    rw [Finset.mem_erase] at ha
    have ha_icc := hA.mem_Icc ha.2
    have hpos : 0 < a := Nat.lt_of_lt_of_le Nat.zero_lt_one ha_icc.1
    have hlcm : n < Nat.lcm q a := hA.lcm_gt hq ha.2 (Ne.symm ha.1)
    have hlcm_le : Nat.lcm q a ≤ q * a := Nat.le_of_dvd (Nat.mul_pos (hA.pos hq) hpos)
      (Nat.lcm_dvd (dvd_mul_right q a) (dvd_mul_left a q))
    have hq6a : q * a ≤ 6 * a := Nat.mul_le_mul_right a hq6
    have hlt : n / 6 < a := by
      apply (Nat.div_lt_iff_lt_mul (by norm_num)).mpr
      omega
    have h5 : n / a ≤ 5 := by
      have h6 : n / a < 6 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
      omega
    have hnd : ∀ k, 1 ≤ k → k ≤ n / a → ¬ q ∣ k * a := by
      intro k hk1 hk hqdvd
      have hkle : k * a ≤ n := le_trans (Nat.mul_le_mul_right a hk) (Nat.div_mul_le_self n a)
      have hd : Nat.lcm q a ∣ k * a := Nat.lcm_dvd hqdvd (dvd_mul_left a k)
      have hle := Nat.le_of_dvd (Nat.mul_pos (by omega) hpos) hd
      omega
    exact multiples_winWeight_ge q n a hpos ha_icc.2 hlt h5 hnd
  have hmain := hA'.sum_le_sum_weight (winWeight q n) (fun m _ => winWeight_nonneg q n m) hcov
  have hsplit := Finset.add_sum_erase A (fun a => (1 : ℝ) / a) hq
  linarith

/-! ### Decomposition of the total mass into four harmonic layers -/

/-- Harmonic sum over `(A, B]` with multiples of `q` removed. -/
noncomputable def layerSum (q A B : ℕ) : ℝ :=
  ∑ m ∈ (Finset.Ioc A B).filter (fun m => ¬ (m % q = 0)), (1 : ℝ) / m

lemma layerSum_mul (q A B : ℕ) (c : ℝ) :
    c * layerSum q A B = ∑ m ∈ Finset.Ioc A B, (if ¬ (m % q = 0) then c / m else 0) := by
  rw [layerSum, Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m _
  split_ifs <;> ring

lemma filter_div_eq (n i : ℕ) (hi : 1 ≤ i) :
    (Finset.Icc 1 n).filter (fun m => n / m = i) = Finset.Ioc (n / (i + 1)) (n / i) := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  by_cases hmn : m ≤ n
  · constructor
    · rintro ⟨⟨h1, _⟩, h⟩
      have hm : 0 < m := h1
      have hmul : m * i ≤ n := by
        have := Nat.div_mul_le_self n m
        rw [h, Nat.mul_comm] at this
        exact this
      have hlow : n / (i + 1) < m := by
        apply (Nat.div_lt_iff_lt_mul (by omega : 0 < i + 1)).mpr
        have h6 : n < (i + 1) * m :=
          (Nat.div_lt_iff_lt_mul hm).mp (by rw [h]; exact Nat.lt_succ_self i)
        rw [Nat.mul_comm]
        exact h6
      exact ⟨hlow, (Nat.le_div_iff_mul_le (by omega : 0 < i)).mpr hmul⟩
    · rintro ⟨hlo, hhi⟩
      have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hlo
      have hmul : m * i ≤ n := (Nat.le_div_iff_mul_le (by omega : 0 < i)).mp hhi
      have hlow : n < m * (i + 1) :=
        (Nat.div_lt_iff_lt_mul (by omega : 0 < i + 1)).mp hlo
      refine ⟨⟨hm, ?_⟩, Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; exact hmul) ?_⟩
      · exact le_trans (Nat.le_mul_of_pos_right m (lt_of_lt_of_le Nat.zero_lt_one hi)) hmul
      · rw [Nat.mul_comm]
        exact hlow
  · have hnm : n < m := by omega
    constructor
    · rintro ⟨⟨_, hm⟩, _⟩
      exact absurd hm hmn
    · rintro ⟨hlo, hhi⟩
      have hmul : m * i ≤ n := (Nat.le_div_iff_mul_le (by omega : 0 < i)).mp hhi
      have hmi : m ≤ m * i := Nat.le_mul_of_pos_right m hi
      omega

lemma winWeight_split (q n m : ℕ) (hm : m ≤ n) :
    winWeight q n m = ∑ i ∈ Finset.Icc 1 5,
      (if n / m = i then (if ¬ (m % q = 0) then winAlpha i / m else 0) else 0) := by
  rw [Finset.sum_ite_eq]
  by_cases hin : n / m ∈ Finset.Icc 1 5
  · have h1 : 1 ≤ n / m := (Finset.mem_Icc.mp hin).1
    have h5 : n / m ≤ 5 := (Finset.mem_Icc.mp hin).2
    have hm0 : 0 < m := by
      have hne : m ≠ 0 := by
        intro h0
        subst h0
        simp at h1
      exact Nat.pos_of_ne_zero hne
    have hlt : n / 6 < m := by
      apply (Nat.div_lt_iff_lt_mul (by norm_num : (0 : ℕ) < 6)).mpr
      have h6 : n < 6 * m := (Nat.div_lt_iff_lt_mul (y := 6) hm0).mp (by omega)
      omega
    simp only [hin, ite_true, winWeight, hlt, hm, true_and]
  · have hout : ¬ n / 6 < m := by
      intro h
      apply hin
      rw [Finset.mem_Icc]
      have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le _) h
      have h1 : 1 ≤ n / m := Nat.div_pos hm hm0
      have h5 : n / m ≤ 5 := by
        have h7 : n / m < 6 := by
          apply (Nat.div_lt_iff_lt_mul hm0).mpr
          have h6 : n < m * 6 := (Nat.div_lt_iff_lt_mul (by norm_num : (0 : ℕ) < 6)).mp h
          omega
        omega
      exact ⟨h1, h5⟩
    simp only [hin, ite_false, winWeight, hout, false_and]

lemma winWeight_total (q n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, winWeight q n m =
      (1 : ℝ) * layerSum q (n / 2) n + (1 / 2 : ℝ) * layerSum q (n / 3) (n / 2) +
        (1 / 6 : ℝ) * layerSum q (n / 4) (n / 3) + (1 / 6 : ℝ) * layerSum q (n / 5) (n / 4) := by
  rw [Finset.sum_congr rfl (fun m hm => winWeight_split q n m (Finset.mem_Icc.mp hm).2)]
  rw [Finset.sum_comm]
  have step : ∀ i ∈ Finset.Icc 1 5,
      (∑ m ∈ Finset.Icc 1 n,
        (if n / m = i then (if ¬ (m % q = 0) then winAlpha i / m else 0) else 0))
        = winAlpha i * layerSum q (n / (i + 1)) (n / i) := by
    intro i hi
    rw [← Finset.sum_filter, filter_div_eq n i (Finset.mem_Icc.mp hi).1,
      ← layerSum_mul q (n / (i + 1)) (n / i) (winAlpha i)]
  rw [Finset.sum_congr rfl step]
  unfold winAlpha
  norm_num [Finset.sum_Icc_succ_top, Finset.Icc_self]

/-! ### Elementary logarithm bounds -/

lemma log_succ_sub_le (t : ℕ) (ht : 1 ≤ t) :
    Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ) ≤ (1 : ℝ) / t := by
  have ht0 : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have ht1 : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
  have h := Real.log_le_sub_one_of_pos (x := ((t + 1 : ℕ) : ℝ) / (t : ℝ)) (div_pos ht1 ht0)
  rw [Real.log_div (ne_of_gt ht1) (ne_of_gt ht0)] at h
  have heq : ((t + 1 : ℕ) : ℝ) / (t : ℝ) - 1 = 1 / (t : ℝ) := by
    push_cast
    field_simp
    ring
  linarith

lemma sum_inv_Ioc_le (A B : ℕ) (hA : 1 ≤ A) (hAB : A ≤ B) :
    ∑ m ∈ Finset.Ioc A B, (1 : ℝ) / m ≤ Real.log (B : ℕ) - Real.log (A : ℕ) := by
  rw [show Finset.Ioc A B = Finset.Icc (A + 1) B from by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega]
  by_cases hle : A + 1 ≤ B
  · calc ∑ m ∈ Finset.Icc (A + 1) B, (1 : ℝ) / m
        ≤ ∑ m ∈ Finset.Icc (A + 1) B, (Real.log (m : ℝ) - Real.log ((m : ℝ) - 1)) :=
          Finset.sum_le_sum fun m hm => inv_le_log_sub (by have := (Finset.mem_Icc.mp hm).1; omega)
      _ = ∑ m ∈ Finset.Icc (A + 1) B, (Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ)) := by
        apply Finset.sum_congr rfl
        intro m hm
        have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
        simp only [Nat.cast_sub hm1, Nat.cast_one]
      _ = Real.log (B : ℕ) - Real.log (A : ℕ) := by
        have h := sum_Icc_sub_telescope (fun k => Real.log ((k - 1 : ℕ) : ℝ)) hle
        simpa using h
  · have hBA : B = A := by omega
    subst hBA
    simp

lemma sum_inv_Ioc_ge (A B : ℕ) (hAB : A ≤ B) :
    Real.log ((B + 1 : ℕ) : ℝ) - Real.log ((A + 1 : ℕ) : ℝ) ≤ ∑ t ∈ Finset.Ioc A B, (1 : ℝ) / t := by
  rw [show Finset.Ioc A B = Finset.Icc (A + 1) B from by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega]
  by_cases hle : A + 1 ≤ B
  · calc Real.log ((B + 1 : ℕ) : ℝ) - Real.log ((A + 1 : ℕ) : ℝ)
        = ∑ t ∈ Finset.Icc (A + 1) B, (Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ)) :=
        (sum_Icc_sub_telescope (fun t => Real.log (t : ℝ)) hle).symm
      _ ≤ ∑ t ∈ Finset.Icc (A + 1) B, (1 : ℝ) / t :=
        Finset.sum_le_sum fun t ht => log_succ_sub_le t (by have := (Finset.mem_Icc.mp ht).1; omega)
  · have hBA : B = A := by omega
    subst hBA
    simp

/-- The multiples of `q` in `(A, B]` carry at least the harmonic mass of `(A/q, B/q]` scaled by `1/q`. -/
lemma multiples_ge (q A B : ℕ) (hq : 0 < q) :
    ∑ t ∈ Finset.Ioc (A / q) (B / q), (1 : ℝ) / (t * q) ≤
      ∑ m ∈ (Finset.Ioc A B).filter (fun m => m % q = 0), (1 : ℝ) / m := by
  have hsub : (Finset.Ioc (A / q) (B / q)).image (fun t => t * q) ⊆
      (Finset.Ioc A B).filter (fun m => m % q = 0) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨t, ht, rfl⟩
    rw [Finset.mem_Ioc] at ht
    rw [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨?_, ?_⟩, Nat.mul_mod_left t q⟩
    · have h1 : (A / q + 1) * q = q * (A / q) + q := by ring
      have h2 : (A / q + 1) * q ≤ t * q := Nat.mul_le_mul_right q (by omega)
      have hd := Nat.div_add_mod A q
      have hlt := Nat.mod_lt A hq
      omega
    · exact le_trans (Nat.mul_le_mul_right q ht.2) (Nat.div_mul_le_self B q)
  calc ∑ t ∈ Finset.Ioc (A / q) (B / q), (1 : ℝ) / (t * q)
      = ∑ t ∈ Finset.Ioc (A / q) (B / q), (1 : ℝ) / ((t * q : ℕ) : ℝ) := by
        apply Finset.sum_congr rfl
        intro t _
        push_cast
        ring
    _ = ∑ m ∈ (Finset.Ioc (A / q) (B / q)).image (fun t => t * q), (1 : ℝ) / m :=
        (Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / (m : ℝ))
          (fun t _ s _ h => Nat.eq_of_mul_eq_mul_right hq h)).symm
    _ ≤ ∑ m ∈ (Finset.Ioc A B).filter (fun m => m % q = 0), (1 : ℝ) / m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

/-- One harmonic layer is at most `(1 - 1/q) (log B - log A) + 1/A`. -/
lemma layerSum_le (q : ℕ) (hq : 0 < q) (A B : ℕ) (hA : 1 ≤ A) (hAB : A ≤ B) :
    layerSum q A B ≤ (1 - (1 : ℝ) / q) * (Real.log (B : ℕ) - Real.log (A : ℕ)) + (1 : ℝ) / (A : ℕ) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqne : (q : ℝ) ≠ 0 := ne_of_gt hq0
  have hA0 : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hB0 : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hsplit : layerSum q A B = (∑ m ∈ Finset.Ioc A B, (1 : ℝ) / m) -
      (∑ m ∈ (Finset.Ioc A B).filter (fun m => m % q = 0), (1 : ℝ) / m) := by
    rw [layerSum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    by_cases h : m % q = 0 <;> simp [h]
  rw [hsplit]
  have hup := sum_inv_Ioc_le A B hA hAB
  have hBq : Real.log (((B + 1 : ℕ) : ℝ) / (q : ℝ)) ≤ Real.log ((B / q + 1 : ℕ) : ℝ) := by
    apply Real.log_le_log (div_pos (by positivity) hq0)
    rw [div_le_iff₀ hq0]
    have hd : (((q : ℕ) * (B / q) + B % q : ℕ) : ℝ) = ((B : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_add_mod B q
    have hc : ((B % q : ℕ) : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by have := Nat.mod_lt B hq; omega)
    have hq1c : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q)]
      norm_num
    have e : (((B / q : ℕ) : ℝ) + 1) * (q : ℝ) = (q : ℝ) * ((B / q : ℕ) : ℝ) + (q : ℝ) := by
      ring
    push_cast at hd ⊢
    linarith
  have hAq : Real.log ((A / q + 1 : ℕ) : ℝ) ≤ Real.log (((A + q : ℕ) : ℝ) / (q : ℝ)) := by
    apply Real.log_le_log (by positivity)
    rw [le_div_iff₀ hq0]
    have hd : (((q : ℕ) * (A / q) + A % q : ℕ) : ℝ) = ((A : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_add_mod A q
    have hmod : (0 : ℝ) ≤ ((A % q : ℕ) : ℝ) := Nat.cast_nonneg _
    have e : (((A / q : ℕ) : ℝ) + 1) * (q : ℝ) = (q : ℝ) * ((A / q : ℕ) : ℝ) + (q : ℝ) := by
      ring
    push_cast at hd ⊢
    linarith
  have hlo : (1 : ℝ) / q * (Real.log ((B / q + 1 : ℕ) : ℝ) - Real.log ((A / q + 1 : ℕ) : ℝ)) ≤
      ∑ m ∈ (Finset.Ioc A B).filter (fun m => m % q = 0), (1 : ℝ) / m := by
    calc (1 : ℝ) / q * (Real.log ((B / q + 1 : ℕ) : ℝ) - Real.log ((A / q + 1 : ℕ) : ℝ))
        ≤ (1 : ℝ) / q * (∑ t ∈ Finset.Ioc (A / q) (B / q), (1 : ℝ) / t) :=
          mul_le_mul_of_nonneg_left (sum_inv_Ioc_ge _ _ (Nat.div_le_div_right hAB)) (by positivity)
      _ = ∑ t ∈ Finset.Ioc (A / q) (B / q), (1 : ℝ) / (t * q) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        field_simp
      _ ≤ _ := multiples_ge q A B hq
  have hBA : Real.log ((A + q : ℕ) : ℝ) - Real.log (A : ℕ) ≤ (q : ℝ) / (A : ℝ) := by
    rw [← Real.log_div (by positivity) (ne_of_gt hA0),
      show ((A + q : ℕ) : ℝ) = (A : ℝ) + (q : ℝ) from by simp]
    have h := Real.log_le_sub_one_of_pos (x := ((A : ℝ) + (q : ℝ)) / (A : ℝ))
      (div_pos (by positivity) hA0)
    have heq : ((A : ℝ) + (q : ℝ)) / (A : ℝ) - 1 = (q : ℝ) / (A : ℝ) := by
      field_simp
      ring
    linarith
  have hBpos : (0 : ℝ) ≤ Real.log ((B + 1 : ℕ) : ℝ) - Real.log (B : ℕ) :=
    sub_nonneg.mpr (Real.log_le_log hB0 (by exact_mod_cast (Nat.le_succ B)))
  rw [Real.log_div (by positivity) hqne] at hBq hAq
  have hX : Real.log ((B + 1 : ℕ) : ℝ) - Real.log ((A + q : ℕ) : ℝ) ≤
      Real.log ((B / q + 1 : ℕ) : ℝ) - Real.log ((A / q + 1 : ℕ) : ℝ) := by linarith
  have hX' := mul_le_mul_of_nonneg_left hX (show (0 : ℝ) ≤ 1 / (q : ℝ) by positivity)
  have e1 : (Real.log (B : ℕ) - Real.log (A : ℕ)) -
      (1 : ℝ) / q * (Real.log ((B + 1 : ℕ) : ℝ) - Real.log ((A + q : ℕ) : ℝ)) =
      (1 - (1 : ℝ) / q) * (Real.log (B : ℕ) - Real.log (A : ℕ)) -
        (1 : ℝ) / q * (Real.log ((B + 1 : ℕ) : ℝ) - Real.log (B : ℕ)) +
        (1 : ℝ) / q * (Real.log ((A + q : ℕ) : ℝ) - Real.log (A : ℕ)) := by ring
  have e2 : (1 : ℝ) / q * ((q : ℝ) / (A : ℝ)) = (1 : ℝ) / (A : ℕ) := by
    field_simp
  have m1 := mul_le_mul_of_nonneg_left hBpos (show (0 : ℝ) ≤ 1 / (q : ℝ) by positivity)
  have m2 := mul_le_mul_of_nonneg_left hBA (show (0 : ℝ) ≤ 1 / (q : ℝ) by positivity)
  linarith

/-- For `s ≤ r ≤ n`: `log (n/s) - log (n/r) ≤ log (r/s) + (r-1)/(n-(r-1))` (floors only lose
`< 1` at the lower endpoint). -/
lemma log_ratio_layer (s r n : ℕ) (hs : 1 ≤ s) (hr : 1 ≤ r) (hsr : s ≤ r) (hn : r ≤ n) :
    Real.log ((n / s : ℕ) : ℝ) - Real.log ((n / r : ℕ) : ℝ) ≤
      Real.log ((r : ℝ) / (s : ℝ)) + ((r - 1 : ℕ) : ℝ) / ((n : ℝ) - ((r - 1 : ℕ) : ℝ)) := by
  have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hns0 : (0 : ℝ) < ((n / s : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_pos (by omega) (by omega))
  have hd : (0 : ℝ) < (n : ℝ) - ((r - 1 : ℕ) : ℝ) := by
    have h : (r - 1 : ℕ) < n := by omega
    have h' : ((r - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast h
    linarith
  have hup : ((n / s : ℕ) : ℝ) ≤ (n : ℝ) / (s : ℝ) := Nat.cast_div_le
  have hlog_up : Real.log ((n / s : ℕ) : ℝ) ≤ Real.log ((n : ℝ) / (s : ℝ)) := Real.log_le_log hns0 hup
  rw [Real.log_div (ne_of_gt hn0) (ne_of_gt hs0)] at hlog_up
  have hlow : ((n : ℝ) - ((r - 1 : ℕ) : ℝ)) / (r : ℝ) ≤ ((n / r : ℕ) : ℝ) := by
    rw [div_le_iff₀ hr0]
    have hd2 : n / r * r + n % r = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n r
    have hlt := Nat.mod_lt n (by omega : 0 < r)
    have hcast : ((n - (r - 1) : ℕ) : ℝ) = ((n : ℝ) - ((r - 1 : ℕ) : ℝ)) := by
      rw [Nat.cast_sub (by omega)]
    rw [← hcast]
    exact_mod_cast (by omega : n - (r - 1) ≤ n / r * r)
  have hlog_low := Real.log_le_log (div_pos hd hr0) hlow
  rw [Real.log_div (ne_of_gt hd) (ne_of_gt hr0)] at hlog_low
  have hsub : Real.log (n : ℝ) - Real.log ((n : ℝ) - ((r - 1 : ℕ) : ℝ)) ≤
      ((r - 1 : ℕ) : ℝ) / ((n : ℝ) - ((r - 1 : ℕ) : ℝ)) := by
    have h := Real.log_le_sub_one_of_pos (x := (n : ℝ) / ((n : ℝ) - ((r - 1 : ℕ) : ℝ)))
      (div_pos hn0 hd)
    rw [Real.log_div (ne_of_gt hn0) (ne_of_gt hd)] at h
    have heq : (n : ℝ) / ((n : ℝ) - ((r - 1 : ℕ) : ℝ)) - 1 =
        ((r - 1 : ℕ) : ℝ) / ((n : ℝ) - ((r - 1 : ℕ) : ℝ)) := by
      field_simp
      ring
    linarith
  rw [Real.log_div (ne_of_gt hr0) (ne_of_gt hs0)]
  linarith

lemma log_layer12 (n : ℕ) (hn : 2 ≤ n) :
    Real.log (n : ℝ) - Real.log ((n / 2 : ℕ) : ℝ) ≤ Real.log 2 + (1 : ℝ) / ((n : ℝ) - 1) := by
  have h := log_ratio_layer 1 2 n (by norm_num) (by norm_num) (by norm_num) (by omega)
  norm_num at h
  rw [one_div]
  linarith

lemma log_layer23 (n : ℕ) (hn : 3 ≤ n) :
    Real.log ((n / 2 : ℕ) : ℝ) - Real.log ((n / 3 : ℕ) : ℝ) ≤
      Real.log ((3 : ℝ) / 2) + (2 : ℝ) / ((n : ℝ) - 2) := by
  have h := log_ratio_layer 2 3 n (by norm_num) (by norm_num) (by norm_num) (by omega)
  norm_num at h
  linarith

lemma log_layer34 (n : ℕ) (hn : 4 ≤ n) :
    Real.log ((n / 3 : ℕ) : ℝ) - Real.log ((n / 4 : ℕ) : ℝ) ≤
      Real.log ((4 : ℝ) / 3) + (3 : ℝ) / ((n : ℝ) - 3) := by
  have h := log_ratio_layer 3 4 n (by norm_num) (by norm_num) (by norm_num) (by omega)
  norm_num at h
  linarith

lemma log_layer45 (n : ℕ) (hn : 5 ≤ n) :
    Real.log ((n / 4 : ℕ) : ℝ) - Real.log ((n / 5 : ℕ) : ℝ) ≤
      Real.log ((5 : ℝ) / 4) + (4 : ℝ) / ((n : ℝ) - 4) := by
  have h := log_ratio_layer 4 5 n (by norm_num) (by norm_num) (by norm_num) (by omega)
  norm_num at h
  linarith

/-! ### The constant `S₄ = (log 360)/6` and the tail bound -/

lemma exp_ge_partial (x : ℝ) (hx : 0 ≤ x) (N : ℕ) :
    ∑ i ∈ Finset.range N, x ^ i / (i.factorial : ℝ) ≤ Real.exp x := by
  rw [Real.exp_eq_exp_ℝ, ← (NormedSpace.expSeries_div_hasSum_exp x).tsum_eq]
  exact (NormedSpace.expSeries_div_hasSum_exp x).summable.sum_le_tsum (Finset.range N) (fun i _ => by positivity)

lemma log_360_lt : Real.log 360 < 5.8865 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  calc (360 : ℝ) < ∑ i ∈ Finset.range 24, (5.8865 : ℝ) ^ i / (i.factorial : ℝ) := by
        norm_num [Finset.sum_range_succ]
    _ ≤ Real.exp 5.8865 := exp_ge_partial _ (by norm_num) _

lemma S4_eq : (1 : ℝ) * Real.log 2 + (1 / 2 : ℝ) * Real.log ((3 : ℝ) / 2) +
      ((1 : ℝ) / 6) * Real.log ((4 : ℝ) / 3) + ((1 : ℝ) / 6) * Real.log ((5 : ℝ) / 4) =
    Real.log 360 / 6 := by
  rw [show (360 : ℝ) = 2 ^ 6 * ((3 : ℝ) / 2) ^ 3 * ((4 : ℝ) / 3) * ((5 : ℝ) / 4) by norm_num,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  ring

lemma div_le_div_den (c x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hc : 0 ≤ c) (h : y ≤ x) : c / x ≤ c / y :=
  (div_le_div_iff₀ hx hy).mpr (mul_le_mul_of_nonneg_left h hc)

/-- Tail bound: for `n ≥ 1001` the total mass is at most an explicit constant. -/
lemma winWeight_tail_core (q n : ℕ) (hq : 2 ≤ q) (hn : 1001 ≤ n) :
    (1 : ℝ) / q +
      ((1 : ℝ) * layerSum q (n / 2) n + (1 / 2 : ℝ) * layerSum q (n / 3) (n / 2) +
        (1 / 6 : ℝ) * layerSum q (n / 4) (n / 3) + (1 / 6 : ℝ) * layerSum q (n / 5) (n / 4)) ≤
    (1 : ℝ) / q +
      (1 - (1 : ℝ) / q) *
        (Real.log 360 / 6 +
          ((1 : ℝ) / 1000 + (1 / 2 : ℝ) * ((2 : ℝ) / 999) +
            ((1 : ℝ) / 6) * ((3 : ℝ) / 998) + ((1 : ℝ) / 6) * ((4 : ℝ) / 997))) +
      ((1 : ℝ) / 500 + (1 / 2 : ℝ) * ((1 : ℝ) / 333) + ((1 : ℝ) / 6) * ((1 : ℝ) / 250) +
        ((1 : ℝ) / 6) * ((1 : ℝ) / 200)) := by
  have hqpos : 0 < q := by omega
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hc : (0 : ℝ) ≤ 1 - (1 : ℝ) / q := by
    have hf : (1 : ℝ) / q ≤ 1 := (div_le_one₀ (by exact_mod_cast hqpos)).mpr hq1
    linarith
  have L1 := layerSum_le q hqpos (n / 2) n (by omega) (by omega)
  have L2 := layerSum_le q hqpos (n / 3) (n / 2) (by omega) (by omega)
  have L3 := layerSum_le q hqpos (n / 4) (n / 3) (by omega) (by omega)
  have L4 := layerSum_le q hqpos (n / 5) (n / 4) (by omega) (by omega)
  have r1 := log_layer12 n (by omega)
  have r2 := log_layer23 n (by omega)
  have r3 := log_layer34 n (by omega)
  have r4 := log_layer45 n (by omega)
  have hnR1 : (1000 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show 1000 + 1 ≤ n by omega)
  have hnR2 : (999 : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (show 999 + 2 ≤ n by omega)
  have hnR3 : (998 : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast (show 998 + 3 ≤ n by omega)
  have hnR4 : (997 : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast (show 997 + 4 ≤ n by omega)
  have b1 := div_le_div_den (1 : ℝ) ((n : ℝ) - 1) 1000 (by linarith) (by norm_num) (by norm_num) (by linarith)
  have b2 := div_le_div_den (2 : ℝ) ((n : ℝ) - 2) 999 (by linarith) (by norm_num) (by norm_num) (by linarith)
  have b3 := div_le_div_den (3 : ℝ) ((n : ℝ) - 3) 998 (by linarith) (by norm_num) (by norm_num) (by linarith)
  have b4 := div_le_div_den (4 : ℝ) ((n : ℝ) - 4) 997 (by linarith) (by norm_num) (by norm_num) (by linarith)
  have b5 := div_le_div_den (1 : ℝ) ((n / 2 : ℕ) : ℝ) 500 (by exact_mod_cast (show 0 < n / 2 by omega))
    (by norm_num) (by norm_num) (by exact_mod_cast (show 500 ≤ n / 2 by omega))
  have b6 := div_le_div_den (1 : ℝ) ((n / 3 : ℕ) : ℝ) 333 (by exact_mod_cast (show 0 < n / 3 by omega))
    (by norm_num) (by norm_num) (by exact_mod_cast (show 333 ≤ n / 3 by omega))
  have b7 := div_le_div_den (1 : ℝ) ((n / 4 : ℕ) : ℝ) 250 (by exact_mod_cast (show 0 < n / 4 by omega))
    (by norm_num) (by norm_num) (by exact_mod_cast (show 250 ≤ n / 4 by omega))
  have b8 := div_le_div_den (1 : ℝ) ((n / 5 : ℕ) : ℝ) 200 (by exact_mod_cast (show 0 < n / 5 by omega))
    (by norm_num) (by norm_num) (by exact_mod_cast (show 200 ≤ n / 5 by omega))
  have L1' : (1 : ℝ) * layerSum q (n / 2) n ≤
      (1 - (1 : ℝ) / q) * ((1 : ℝ) * (Real.log (n : ℝ) - Real.log ((n / 2 : ℕ) : ℝ))) +
        (1 : ℝ) * (1 / ((n / 2 : ℕ) : ℝ)) := by
    have h := L1; ring_nf at h ⊢; linarith
  have L2' : (1 / 2 : ℝ) * layerSum q (n / 3) (n / 2) ≤
      (1 - (1 : ℝ) / q) * ((1 / 2 : ℝ) * (Real.log ((n / 2 : ℕ) : ℝ) - Real.log ((n / 3 : ℕ) : ℝ))) +
        (1 / 2 : ℝ) * (1 / ((n / 3 : ℕ) : ℝ)) := by
    have h := L2; ring_nf at h ⊢; linarith
  have L3' : (1 / 6 : ℝ) * layerSum q (n / 4) (n / 3) ≤
      (1 - (1 : ℝ) / q) * ((1 / 6 : ℝ) * (Real.log ((n / 3 : ℕ) : ℝ) - Real.log ((n / 4 : ℕ) : ℝ))) +
        (1 / 6 : ℝ) * (1 / ((n / 4 : ℕ) : ℝ)) := by
    have h := L3; ring_nf at h ⊢; linarith
  have L4' : (1 / 6 : ℝ) * layerSum q (n / 5) (n / 4) ≤
      (1 - (1 : ℝ) / q) * ((1 / 6 : ℝ) * (Real.log ((n / 4 : ℕ) : ℝ) - Real.log ((n / 5 : ℕ) : ℝ))) +
        (1 / 6 : ℝ) * (1 / ((n / 5 : ℕ) : ℝ)) := by
    have h := L4; ring_nf at h ⊢; linarith
  have m1 := mul_le_mul_of_nonneg_left r1 hc
  have m2 := mul_le_mul_of_nonneg_left r2 hc
  have m3 := mul_le_mul_of_nonneg_left r3 hc
  have m4 := mul_le_mul_of_nonneg_left r4 hc
  have k1 := mul_le_mul_of_nonneg_left b1 hc
  have k2 := mul_le_mul_of_nonneg_left b2 hc
  have k3 := mul_le_mul_of_nonneg_left b3 hc
  have k4 := mul_le_mul_of_nonneg_left b4 hc
  rw [← S4_eq]
  linarith

theorem winWeight_tail (q n : ℕ) (hq : 2 ≤ q) (hq6 : q ≤ 6) (hn : 1001 ≤ n) :
    (1 : ℝ) / q + ∑ m ∈ Finset.Icc 1 n, winWeight q n m < 1 := by
  rw [winWeight_total q n]
  have h := winWeight_tail_core q n hq hn
  have hqpos : 0 < q := by omega
  have hcpos : (0 : ℝ) < 1 - (1 : ℝ) / q := by
    have hf : (1 : ℝ) / q < 1 := (div_lt_one₀ (by exact_mod_cast hqpos)).mpr (by exact_mod_cast (show 1 < q by omega))
    linarith
  have hSlt : (1 - (1 : ℝ) / q) * (Real.log 360 / 6) < (1 - (1 : ℝ) / q) * (5.8865 / 6) := by
    have h0 := mul_lt_mul_of_pos_left log_360_lt hcpos
    convert mul_lt_mul_of_pos_left h0 (by norm_num : (0 : ℝ) < 1 / 6) using 1 <;> ring
  have hE1 : (1 : ℝ) / 1000 + (1 / 2 : ℝ) * ((2 : ℝ) / 999) +
      ((1 : ℝ) / 6) * ((3 : ℝ) / 998) + ((1 : ℝ) / 6) * ((4 : ℝ) / 997) < 33 / 10000 := by norm_num
  have hE2 : (1 : ℝ) / 500 + (1 / 2 : ℝ) * ((1 : ℝ) / 333) + ((1 : ℝ) / 6) * ((1 : ℝ) / 250) +
      ((1 : ℝ) / 6) * ((1 : ℝ) / 200) < 1 / 199 := by norm_num
  have hmul1 := mul_lt_mul_of_pos_left hE1 hcpos
  rcases show q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 by omega with rfl | rfl | rfl | rfl | rfl <;>
    norm_num at hSlt hmul1 <;> linarith

/-! ### Exact finite checks (`201 ≤ n ≤ 1000`), pure `ℕ` `decide` -/

/-- Append law for `natSumFrom`. -/
lemma natSumFrom_add (f : ℕ → ℕ) : ∀ (k a j : ℕ), natSumFrom f a (k + j) = natSumFrom f a k + natSumFrom f (a + k) j := by
  intro k
  induction k with
  | zero =>
    intro a j
    simp [natSumFrom]
  | succ k ih =>
    intro a j
    rw [Nat.add_right_comm k 1 j, natSumFrom, ih (a + 1) j,
      show a + 1 + k = a + (k + 1) from by rw [Nat.add_right_comm]; exact Nat.add_assoc a k 1]
    rw [natSumFrom]
    omega

/-- Binary-split sum of `f` over `k` consecutive values starting at `a`: at most `d` levels of
splitting on top of base chunks of at most `64` values, so every pure-kernel reduction of a
certificate stays well within the default recursion depth. -/
def natSumBin (f : ℕ → ℕ) (a k : ℕ) : ℕ → ℕ
  | 0 => natSumFrom f a k
  | d + 1 =>
    if k ≤ 64 then natSumFrom f a k
    else natSumBin f a (k / 2) d + natSumBin f (a + k / 2) (k - k / 2) d

lemma natSumBin_eq (f : ℕ → ℕ) : ∀ (d a k : ℕ), k ≤ 64 * 2 ^ d → natSumBin f a k d = natSumFrom f a k := by
  intro d
  induction d with
  | zero =>
    intro a k _
    simp [natSumBin]
  | succ d ih =>
    intro a k h
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    rw [natSumBin]
    split_ifs with h64
    · rfl
    · rw [ih a (k / 2) (by omega), ih (a + k / 2) (k - k / 2) (by omega), ← natSumFrom_add,
        show k / 2 + (k - k / 2) = k from by omega]

/-- Rounded integer certificate: `(10^6 / q + 1)` plus the rounded layer sums is `< 10^6`. -/
def winCheck (q n : ℕ) : Bool :=
  ((1000000 / q + 1) +
    natSumBin (fun m => if decide (¬ (m % q = 0)) then 1000000 / (1 * m) + 1 else 0)
      (n / 2 + 1) (n - n / 2) 3 +
    natSumBin (fun m => if decide (¬ (m % q = 0)) then 1000000 / (2 * m) + 1 else 0)
      (n / 3 + 1) (n / 2 - n / 3) 3 +
    natSumBin (fun m => if decide (¬ (m % q = 0)) then 1000000 / (6 * m) + 1 else 0)
      (n / 4 + 1) (n / 3 - n / 4) 3 +
    natSumBin (fun m => if decide (¬ (m % q = 0)) then 1000000 / (6 * m) + 1 else 0)
      (n / 5 + 1) (n / 4 - n / 5) 3) < 1000000

/-- One layer of the rounded certificate dominates `(1/c) * layerSum`. -/
lemma layerSum_le_nat (q A B D c : ℕ) (hD : 0 < D) (hc : 0 < c)
    (hpos : ∀ m ∈ (Finset.Ioc A B).filter (fun m => ¬ (m % q = 0)), 0 < m) :
    ((1 : ℝ) / c) * layerSum q A B ≤
      ((natSumFrom (fun m => if decide (¬ (m % q = 0)) then D / (c * m) + 1 else 0)
        (A + 1) (B - A) : ℕ) : ℝ) / (D : ℝ) := by
  have hset : (Finset.Ioc A B).filter (fun m => ¬ (m % q = 0)) =
      (Finset.Ioc A B).filter (fun m => decide (¬ (m % q = 0)) = true) := by
    ext m
    simp
  rw [layerSum_mul q A B ((1 : ℝ) / c),
    ← sum_Ioc_filter_eq_natSumFrom A B (fun m => decide (¬ (m % q = 0))) (fun m => D / (c * m) + 1),
    ← hset, Nat.cast_sum, Finset.sum_div, ← Finset.sum_filter]
  apply Finset.sum_le_sum
  intro m hm
  have hpm := hpos m hm
  calc ((1 : ℝ) / (c : ℕ)) / (m : ℝ) = (1 : ℝ) / ((c * m : ℕ) : ℝ) := by push_cast; ring
    _ ≤ (((D / (c * m) + 1 : ℕ) : ℝ) / (D : ℝ)) := inv_le_div_ceil D (c * m) hD (Nat.mul_pos hc hpm)

lemma winCheck_sound (q n : ℕ) (hq : 0 < q) (hn : n ≤ 1000) (hchk : winCheck q n = true) :
    (1 : ℝ) / q +
      ((1 : ℝ) * layerSum q (n / 2) n + (1 / 2 : ℝ) * layerSum q (n / 3) (n / 2) +
        (1 / 6 : ℝ) * layerSum q (n / 4) (n / 3) + (1 / 6 : ℝ) * layerSum q (n / 5) (n / 4)) < 1 := by
  have hpos : ∀ m ∈ (Finset.Ioc (n / 5) n).filter (fun m => ¬ (m % q = 0)), 0 < m := by
    intro m hm
    have h := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1
    omega
  have hsub : ∀ (A B : ℕ), n / 5 ≤ A → A ≤ B → B ≤ n →
      ∀ m ∈ (Finset.Ioc A B).filter (fun m => ¬ (m % q = 0)), 0 < m := by
    intro A B _hle _hAB _hB m hm
    have h1 : n / 5 < m := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1; omega
    have h2 : m ≤ n := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).2; omega
    exact hpos m (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1, h2⟩, (Finset.mem_filter.mp hm).2⟩)
  have N1 := layerSum_le_nat q (n / 2) n 1000000 1 (by norm_num) (by norm_num) (hsub _ _ (by omega) (by omega) le_rfl)
  have N2 := layerSum_le_nat q (n / 3) (n / 2) 1000000 2 (by norm_num) (by norm_num) (hsub _ _ (by omega) (by omega) (by omega))
  have N3 := layerSum_le_nat q (n / 4) (n / 3) 1000000 6 (by norm_num) (by norm_num) (hsub _ _ (by omega) (by omega) (by omega))
  have N4 := layerSum_le_nat q (n / 5) (n / 4) 1000000 6 (by norm_num) (by norm_num) (hsub _ _ (by omega) (by omega) (by omega))
  have hq1 : (1 : ℝ) / q ≤ ((1000000 / q + 1 : ℕ) : ℝ) / ((1000000 : ℕ) : ℝ) :=
    inv_le_div_ceil 1000000 q (by norm_num) hq
  have c1 : ((1 : ℝ) / (1 : ℕ)) * layerSum q (n / 2) n = (1 : ℝ) * layerSum q (n / 2) n := by norm_num
  have c2 : ((1 : ℝ) / (2 : ℕ)) * layerSum q (n / 3) (n / 2) = (1 / 2 : ℝ) * layerSum q (n / 3) (n / 2) := by
    norm_num
  have c3 : ((1 : ℝ) / (6 : ℕ)) * layerSum q (n / 4) (n / 3) = (1 / 6 : ℝ) * layerSum q (n / 4) (n / 3) := by
    norm_num
  have c4 : ((1 : ℝ) / (6 : ℕ)) * layerSum q (n / 5) (n / 4) = (1 / 6 : ℝ) * layerSum q (n / 5) (n / 4) := by
    norm_num
  rw [c1] at N1
  rw [c2] at N2
  rw [c3] at N3
  rw [c4] at N4
  have hb : ∀ (f : ℕ → ℕ) (a k : ℕ), k ≤ 512 → natSumBin f a k 3 = natSumFrom f a k := by
    intro f a k hk
    exact natSumBin_eq f 3 a k (by simpa using hk)
  unfold winCheck at hchk
  rw [hb _ _ _ (by omega), hb _ _ _ (by omega), hb _ _ _ (by omega), hb _ _ _ (by omega)] at hchk
  have hnat : (((1000000 / q + 1) +
      natSumFrom (fun m => if decide (¬ (m % q = 0)) then 1000000 / (1 * m) + 1 else 0)
        (n / 2 + 1) (n - n / 2) +
      natSumFrom (fun m => if decide (¬ (m % q = 0)) then 1000000 / (2 * m) + 1 else 0)
        (n / 3 + 1) (n / 2 - n / 3) +
      natSumFrom (fun m => if decide (¬ (m % q = 0)) then 1000000 / (6 * m) + 1 else 0)
        (n / 4 + 1) (n / 3 - n / 4) +
      natSumFrom (fun m => if decide (¬ (m % q = 0)) then 1000000 / (6 * m) + 1 else 0)
        (n / 5 + 1) (n / 4 - n / 5) : ℕ)) < 1000000 :=
    of_decide_eq_true hchk
  have hfrac : (((1000000 / q + 1 : ℕ) : ℝ) +
      ((natSumFrom (fun m => if decide (¬ (m % q = 0)) then 1000000 / (1 * m) + 1 else 0)
        (n / 2 + 1) (n - n / 2) : ℕ) : ℝ) +
      ((natSumFrom (fun m => if decide (¬ (m % q = 0)) then 1000000 / (2 * m) + 1 else 0)
        (n / 3 + 1) (n / 2 - n / 3) : ℕ) : ℝ) +
      ((natSumFrom (fun m => if decide (¬ (m % q = 0)) then 1000000 / (6 * m) + 1 else 0)
        (n / 4 + 1) (n / 3 - n / 4) : ℕ) : ℝ) +
      ((natSumFrom (fun m => if decide (¬ (m % q = 0)) then 1000000 / (6 * m) + 1 else 0)
        (n / 5 + 1) (n / 4 - n / 5) : ℕ) : ℝ)) / ((1000000 : ℕ) : ℝ) <
      (1 : ℝ) := by
    rw [div_lt_iff₀ (by exact_mod_cast (show (0 : ℕ) < 1000000 by norm_num)), one_mul]
    push_cast
    exact_mod_cast hnat
  linarith

theorem allNatFrom_append {p : ℕ → Bool} : ∀ (k a j : ℕ), allNatFrom p a k = true →
    allNatFrom p (a + k) j = true → allNatFrom p a (k + j) = true := by
  intro k
  induction k with
  | zero =>
    intro a j _ h2
    simpa [allNatFrom] using h2
  | succ k ih =>
    intro a j h1 h2
    have h2' : allNatFrom p (a + 1 + k) j = true := by
      rw [Nat.add_right_comm]
      exact h2
    rw [Nat.add_right_comm]
    simp only [allNatFrom, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih (a + 1) j h1.2 h2'⟩

/-- Both certificates `q = 5` and `q = 6` hold for `n`. -/
def winCheckAll (n : ℕ) : Bool := winCheck 5 n && winCheck 6 n

/-- Kernel `decide` blocks for `201 ≤ n ≤ 1000` (ten values of `n` per block, so every pure-kernel
reduction stays well within the default recursion depth). -/
lemma win_ok_201 : allNatFrom winCheckAll 201 10 = true := by decide
lemma win_ok_211 : allNatFrom winCheckAll 211 10 = true := by decide
lemma win_ok_221 : allNatFrom winCheckAll 221 10 = true := by decide
lemma win_ok_231 : allNatFrom winCheckAll 231 10 = true := by decide
lemma win_ok_241 : allNatFrom winCheckAll 241 10 = true := by decide
lemma win_ok_251 : allNatFrom winCheckAll 251 10 = true := by decide
lemma win_ok_261 : allNatFrom winCheckAll 261 10 = true := by decide
lemma win_ok_271 : allNatFrom winCheckAll 271 10 = true := by decide
lemma win_ok_281 : allNatFrom winCheckAll 281 10 = true := by decide
lemma win_ok_291 : allNatFrom winCheckAll 291 10 = true := by decide
lemma win_ok_301 : allNatFrom winCheckAll 301 10 = true := by decide
lemma win_ok_311 : allNatFrom winCheckAll 311 10 = true := by decide
lemma win_ok_321 : allNatFrom winCheckAll 321 10 = true := by decide
lemma win_ok_331 : allNatFrom winCheckAll 331 10 = true := by decide
lemma win_ok_341 : allNatFrom winCheckAll 341 10 = true := by decide
lemma win_ok_351 : allNatFrom winCheckAll 351 10 = true := by decide
lemma win_ok_361 : allNatFrom winCheckAll 361 10 = true := by decide
lemma win_ok_371 : allNatFrom winCheckAll 371 10 = true := by decide
lemma win_ok_381 : allNatFrom winCheckAll 381 10 = true := by decide
lemma win_ok_391 : allNatFrom winCheckAll 391 10 = true := by decide
lemma win_ok_401 : allNatFrom winCheckAll 401 10 = true := by decide
lemma win_ok_411 : allNatFrom winCheckAll 411 10 = true := by decide
lemma win_ok_421 : allNatFrom winCheckAll 421 10 = true := by decide
lemma win_ok_431 : allNatFrom winCheckAll 431 10 = true := by decide
lemma win_ok_441 : allNatFrom winCheckAll 441 10 = true := by decide
lemma win_ok_451 : allNatFrom winCheckAll 451 10 = true := by decide
lemma win_ok_461 : allNatFrom winCheckAll 461 10 = true := by decide
lemma win_ok_471 : allNatFrom winCheckAll 471 10 = true := by decide
lemma win_ok_481 : allNatFrom winCheckAll 481 10 = true := by decide
lemma win_ok_491 : allNatFrom winCheckAll 491 10 = true := by decide
lemma win_ok_501 : allNatFrom winCheckAll 501 10 = true := by decide
lemma win_ok_511 : allNatFrom winCheckAll 511 10 = true := by decide
lemma win_ok_521 : allNatFrom winCheckAll 521 10 = true := by decide
lemma win_ok_531 : allNatFrom winCheckAll 531 10 = true := by decide
lemma win_ok_541 : allNatFrom winCheckAll 541 10 = true := by decide
lemma win_ok_551 : allNatFrom winCheckAll 551 10 = true := by decide
lemma win_ok_561 : allNatFrom winCheckAll 561 10 = true := by decide
lemma win_ok_571 : allNatFrom winCheckAll 571 10 = true := by decide
lemma win_ok_581 : allNatFrom winCheckAll 581 10 = true := by decide
lemma win_ok_591 : allNatFrom winCheckAll 591 10 = true := by decide
lemma win_ok_601 : allNatFrom winCheckAll 601 10 = true := by decide
lemma win_ok_611 : allNatFrom winCheckAll 611 10 = true := by decide
lemma win_ok_621 : allNatFrom winCheckAll 621 10 = true := by decide
lemma win_ok_631 : allNatFrom winCheckAll 631 10 = true := by decide
lemma win_ok_641 : allNatFrom winCheckAll 641 10 = true := by decide
lemma win_ok_651 : allNatFrom winCheckAll 651 10 = true := by decide
lemma win_ok_661 : allNatFrom winCheckAll 661 10 = true := by decide
lemma win_ok_671 : allNatFrom winCheckAll 671 10 = true := by decide
lemma win_ok_681 : allNatFrom winCheckAll 681 10 = true := by decide
lemma win_ok_691 : allNatFrom winCheckAll 691 10 = true := by decide
lemma win_ok_701 : allNatFrom winCheckAll 701 10 = true := by decide
lemma win_ok_711 : allNatFrom winCheckAll 711 10 = true := by decide
lemma win_ok_721 : allNatFrom winCheckAll 721 10 = true := by decide
lemma win_ok_731 : allNatFrom winCheckAll 731 10 = true := by decide
lemma win_ok_741 : allNatFrom winCheckAll 741 10 = true := by decide
lemma win_ok_751 : allNatFrom winCheckAll 751 10 = true := by decide
lemma win_ok_761 : allNatFrom winCheckAll 761 10 = true := by decide
lemma win_ok_771 : allNatFrom winCheckAll 771 10 = true := by decide
lemma win_ok_781 : allNatFrom winCheckAll 781 10 = true := by decide
lemma win_ok_791 : allNatFrom winCheckAll 791 10 = true := by decide
lemma win_ok_801 : allNatFrom winCheckAll 801 10 = true := by decide
lemma win_ok_811 : allNatFrom winCheckAll 811 10 = true := by decide
lemma win_ok_821 : allNatFrom winCheckAll 821 10 = true := by decide
lemma win_ok_831 : allNatFrom winCheckAll 831 10 = true := by decide
lemma win_ok_841 : allNatFrom winCheckAll 841 10 = true := by decide
lemma win_ok_851 : allNatFrom winCheckAll 851 10 = true := by decide
lemma win_ok_861 : allNatFrom winCheckAll 861 10 = true := by decide
lemma win_ok_871 : allNatFrom winCheckAll 871 10 = true := by decide
lemma win_ok_881 : allNatFrom winCheckAll 881 10 = true := by decide
lemma win_ok_891 : allNatFrom winCheckAll 891 10 = true := by decide
lemma win_ok_901 : allNatFrom winCheckAll 901 10 = true := by decide
lemma win_ok_911 : allNatFrom winCheckAll 911 10 = true := by decide
lemma win_ok_921 : allNatFrom winCheckAll 921 10 = true := by decide
lemma win_ok_931 : allNatFrom winCheckAll 931 10 = true := by decide
lemma win_ok_941 : allNatFrom winCheckAll 941 10 = true := by decide
lemma win_ok_951 : allNatFrom winCheckAll 951 10 = true := by decide
lemma win_ok_961 : allNatFrom winCheckAll 961 10 = true := by decide
lemma win_ok_971 : allNatFrom winCheckAll 971 10 = true := by decide
lemma win_ok_981 : allNatFrom winCheckAll 981 10 = true := by decide
lemma win_ok_991 : allNatFrom winCheckAll 991 10 = true := by decide

lemma winCheck_range : allNatFrom winCheckAll 201 800 = true := by
  have h20 : allNatFrom winCheckAll 201 20 = true := allNatFrom_append 10 201 10 win_ok_201 win_ok_211
  have h30 : allNatFrom winCheckAll 201 30 = true := allNatFrom_append 20 201 10 h20 win_ok_221
  have h40 : allNatFrom winCheckAll 201 40 = true := allNatFrom_append 30 201 10 h30 win_ok_231
  have h50 : allNatFrom winCheckAll 201 50 = true := allNatFrom_append 40 201 10 h40 win_ok_241
  have h60 : allNatFrom winCheckAll 201 60 = true := allNatFrom_append 50 201 10 h50 win_ok_251
  have h70 : allNatFrom winCheckAll 201 70 = true := allNatFrom_append 60 201 10 h60 win_ok_261
  have h80 : allNatFrom winCheckAll 201 80 = true := allNatFrom_append 70 201 10 h70 win_ok_271
  have h90 : allNatFrom winCheckAll 201 90 = true := allNatFrom_append 80 201 10 h80 win_ok_281
  have h100 : allNatFrom winCheckAll 201 100 = true := allNatFrom_append 90 201 10 h90 win_ok_291
  have h110 : allNatFrom winCheckAll 201 110 = true := allNatFrom_append 100 201 10 h100 win_ok_301
  have h120 : allNatFrom winCheckAll 201 120 = true := allNatFrom_append 110 201 10 h110 win_ok_311
  have h130 : allNatFrom winCheckAll 201 130 = true := allNatFrom_append 120 201 10 h120 win_ok_321
  have h140 : allNatFrom winCheckAll 201 140 = true := allNatFrom_append 130 201 10 h130 win_ok_331
  have h150 : allNatFrom winCheckAll 201 150 = true := allNatFrom_append 140 201 10 h140 win_ok_341
  have h160 : allNatFrom winCheckAll 201 160 = true := allNatFrom_append 150 201 10 h150 win_ok_351
  have h170 : allNatFrom winCheckAll 201 170 = true := allNatFrom_append 160 201 10 h160 win_ok_361
  have h180 : allNatFrom winCheckAll 201 180 = true := allNatFrom_append 170 201 10 h170 win_ok_371
  have h190 : allNatFrom winCheckAll 201 190 = true := allNatFrom_append 180 201 10 h180 win_ok_381
  have h200 : allNatFrom winCheckAll 201 200 = true := allNatFrom_append 190 201 10 h190 win_ok_391
  have h210 : allNatFrom winCheckAll 201 210 = true := allNatFrom_append 200 201 10 h200 win_ok_401
  have h220 : allNatFrom winCheckAll 201 220 = true := allNatFrom_append 210 201 10 h210 win_ok_411
  have h230 : allNatFrom winCheckAll 201 230 = true := allNatFrom_append 220 201 10 h220 win_ok_421
  have h240 : allNatFrom winCheckAll 201 240 = true := allNatFrom_append 230 201 10 h230 win_ok_431
  have h250 : allNatFrom winCheckAll 201 250 = true := allNatFrom_append 240 201 10 h240 win_ok_441
  have h260 : allNatFrom winCheckAll 201 260 = true := allNatFrom_append 250 201 10 h250 win_ok_451
  have h270 : allNatFrom winCheckAll 201 270 = true := allNatFrom_append 260 201 10 h260 win_ok_461
  have h280 : allNatFrom winCheckAll 201 280 = true := allNatFrom_append 270 201 10 h270 win_ok_471
  have h290 : allNatFrom winCheckAll 201 290 = true := allNatFrom_append 280 201 10 h280 win_ok_481
  have h300 : allNatFrom winCheckAll 201 300 = true := allNatFrom_append 290 201 10 h290 win_ok_491
  have h310 : allNatFrom winCheckAll 201 310 = true := allNatFrom_append 300 201 10 h300 win_ok_501
  have h320 : allNatFrom winCheckAll 201 320 = true := allNatFrom_append 310 201 10 h310 win_ok_511
  have h330 : allNatFrom winCheckAll 201 330 = true := allNatFrom_append 320 201 10 h320 win_ok_521
  have h340 : allNatFrom winCheckAll 201 340 = true := allNatFrom_append 330 201 10 h330 win_ok_531
  have h350 : allNatFrom winCheckAll 201 350 = true := allNatFrom_append 340 201 10 h340 win_ok_541
  have h360 : allNatFrom winCheckAll 201 360 = true := allNatFrom_append 350 201 10 h350 win_ok_551
  have h370 : allNatFrom winCheckAll 201 370 = true := allNatFrom_append 360 201 10 h360 win_ok_561
  have h380 : allNatFrom winCheckAll 201 380 = true := allNatFrom_append 370 201 10 h370 win_ok_571
  have h390 : allNatFrom winCheckAll 201 390 = true := allNatFrom_append 380 201 10 h380 win_ok_581
  have h400 : allNatFrom winCheckAll 201 400 = true := allNatFrom_append 390 201 10 h390 win_ok_591
  have h410 : allNatFrom winCheckAll 201 410 = true := allNatFrom_append 400 201 10 h400 win_ok_601
  have h420 : allNatFrom winCheckAll 201 420 = true := allNatFrom_append 410 201 10 h410 win_ok_611
  have h430 : allNatFrom winCheckAll 201 430 = true := allNatFrom_append 420 201 10 h420 win_ok_621
  have h440 : allNatFrom winCheckAll 201 440 = true := allNatFrom_append 430 201 10 h430 win_ok_631
  have h450 : allNatFrom winCheckAll 201 450 = true := allNatFrom_append 440 201 10 h440 win_ok_641
  have h460 : allNatFrom winCheckAll 201 460 = true := allNatFrom_append 450 201 10 h450 win_ok_651
  have h470 : allNatFrom winCheckAll 201 470 = true := allNatFrom_append 460 201 10 h460 win_ok_661
  have h480 : allNatFrom winCheckAll 201 480 = true := allNatFrom_append 470 201 10 h470 win_ok_671
  have h490 : allNatFrom winCheckAll 201 490 = true := allNatFrom_append 480 201 10 h480 win_ok_681
  have h500 : allNatFrom winCheckAll 201 500 = true := allNatFrom_append 490 201 10 h490 win_ok_691
  have h510 : allNatFrom winCheckAll 201 510 = true := allNatFrom_append 500 201 10 h500 win_ok_701
  have h520 : allNatFrom winCheckAll 201 520 = true := allNatFrom_append 510 201 10 h510 win_ok_711
  have h530 : allNatFrom winCheckAll 201 530 = true := allNatFrom_append 520 201 10 h520 win_ok_721
  have h540 : allNatFrom winCheckAll 201 540 = true := allNatFrom_append 530 201 10 h530 win_ok_731
  have h550 : allNatFrom winCheckAll 201 550 = true := allNatFrom_append 540 201 10 h540 win_ok_741
  have h560 : allNatFrom winCheckAll 201 560 = true := allNatFrom_append 550 201 10 h550 win_ok_751
  have h570 : allNatFrom winCheckAll 201 570 = true := allNatFrom_append 560 201 10 h560 win_ok_761
  have h580 : allNatFrom winCheckAll 201 580 = true := allNatFrom_append 570 201 10 h570 win_ok_771
  have h590 : allNatFrom winCheckAll 201 590 = true := allNatFrom_append 580 201 10 h580 win_ok_781
  have h600 : allNatFrom winCheckAll 201 600 = true := allNatFrom_append 590 201 10 h590 win_ok_791
  have h610 : allNatFrom winCheckAll 201 610 = true := allNatFrom_append 600 201 10 h600 win_ok_801
  have h620 : allNatFrom winCheckAll 201 620 = true := allNatFrom_append 610 201 10 h610 win_ok_811
  have h630 : allNatFrom winCheckAll 201 630 = true := allNatFrom_append 620 201 10 h620 win_ok_821
  have h640 : allNatFrom winCheckAll 201 640 = true := allNatFrom_append 630 201 10 h630 win_ok_831
  have h650 : allNatFrom winCheckAll 201 650 = true := allNatFrom_append 640 201 10 h640 win_ok_841
  have h660 : allNatFrom winCheckAll 201 660 = true := allNatFrom_append 650 201 10 h650 win_ok_851
  have h670 : allNatFrom winCheckAll 201 670 = true := allNatFrom_append 660 201 10 h660 win_ok_861
  have h680 : allNatFrom winCheckAll 201 680 = true := allNatFrom_append 670 201 10 h670 win_ok_871
  have h690 : allNatFrom winCheckAll 201 690 = true := allNatFrom_append 680 201 10 h680 win_ok_881
  have h700 : allNatFrom winCheckAll 201 700 = true := allNatFrom_append 690 201 10 h690 win_ok_891
  have h710 : allNatFrom winCheckAll 201 710 = true := allNatFrom_append 700 201 10 h700 win_ok_901
  have h720 : allNatFrom winCheckAll 201 720 = true := allNatFrom_append 710 201 10 h710 win_ok_911
  have h730 : allNatFrom winCheckAll 201 730 = true := allNatFrom_append 720 201 10 h720 win_ok_921
  have h740 : allNatFrom winCheckAll 201 740 = true := allNatFrom_append 730 201 10 h730 win_ok_931
  have h750 : allNatFrom winCheckAll 201 750 = true := allNatFrom_append 740 201 10 h740 win_ok_941
  have h760 : allNatFrom winCheckAll 201 760 = true := allNatFrom_append 750 201 10 h750 win_ok_951
  have h770 : allNatFrom winCheckAll 201 770 = true := allNatFrom_append 760 201 10 h760 win_ok_961
  have h780 : allNatFrom winCheckAll 201 780 = true := allNatFrom_append 770 201 10 h770 win_ok_971
  have h790 : allNatFrom winCheckAll 201 790 = true := allNatFrom_append 780 201 10 h780 win_ok_981
  have h800 : allNatFrom winCheckAll 201 800 = true := allNatFrom_append 790 201 10 h790 win_ok_991
  exact h800

/-- If `q ∈ A` with `q = 5` or `q = 6`, the reciprocal sum of `A` is `< 1` for every `n ≥ 201`. -/
theorem sum_lt_one_of_mem_five_six {n : ℕ} {A : Finset ℕ} (hA : IsLcmFree n A) (hn : 201 ≤ n)
    {q : ℕ} (hq : q ∈ A) (hq56 : q = 5 ∨ q = 6) : ∑ a ∈ A, (1 : ℝ) / a < 1 := by
  have hq6 : q ≤ 6 := by rcases hq56 with rfl | rfl <;> norm_num
  have hq2 : 2 ≤ q := by rcases hq56 with rfl | rfl <;> norm_num
  have hle := sum_le_of_mem_window q hA hq hq6
  rw [winWeight_total q n] at hle
  by_cases hn1 : 1001 ≤ n
  · have h := winWeight_tail q n hq2 hq6 hn1
    rw [winWeight_total q n] at h
    linarith
  · have hall := allNatFrom_true (winCheck_range) n (by omega) (by omega)
    have hchk : winCheck q n = true := by
      rw [winCheckAll, Bool.and_eq_true] at hall
      rcases hq56 with rfl | rfl
      · exact hall.1
      · exact hall.2
    have hsnd := winCheck_sound q n (by omega) (by omega) hchk
    linarith

/-- Uniform quantitative form: any LCM-free set containing an element `q ∈ {2, …, 6}` has
reciprocal sum `< 1` as soon as `n ≥ 1001`. -/
theorem sum_lt_one_of_mem_le_six_thm (n : ℕ) (A : Finset ℕ) (hA : IsLcmFree n A) (hn : 1001 ≤ n)
    (q : ℕ) (hq : q ∈ A) (hq2 : 2 ≤ q) (hq6 : q ≤ 6) : ∑ a ∈ A, (1 : ℝ) / a < 1 := by
  have hle := sum_le_of_mem_window q hA hq hq6
  have h := winWeight_tail q n hq2 hq6 hn
  linarith

end Erdos542Proof

end
