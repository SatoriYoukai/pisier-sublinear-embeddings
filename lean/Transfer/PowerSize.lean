import Mathlib

/-! Fitting the sample count into n coordinates at the exact width ⌊n^α⌋. -/

noncomputable section
namespace Pisier.Transfer
open Filter

/-- The requested width is nonzero and never exceeds the ambient dimension,
even below the threshold for the sampling construction. -/
theorem floor_width {α : ℝ} (ha : 0 < α) (hb : α < 1) {n : ℕ} (hn : 0 < n) :
    0 < ⌊(n : ℝ) ^ α⌋₊ ∧ ⌊(n : ℝ) ^ α⌋₊ ≤ n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨Nat.floor_pos.mpr (Real.one_le_rpow hn1 ha.le),
    Nat.floor_le_of_le ((Real.rpow_le_rpow_of_exponent_le hn1 hb.le).trans_eq
      (Real.rpow_one _))⟩

private theorem choose_depth {α : ℝ} (hb : α < 1) :
    ∃ r : ℕ, 3 ≤ r ∧ 0 < 1 - α * (1 + 3 / (r : ℝ)) := by
  obtain ⟨r, hr⟩ := exists_nat_gt (max 3 (3 * α / (1 - α)))
  have hr3 : (3 : ℝ) < r := (le_max_left _ _).trans_lt hr
  have hr0 : (0 : ℝ) < r := by linarith only [hr3]
  have h : 3 * α / (1 - α) < r := (le_max_right _ _).trans_lt hr
  have hsmall : α * (3 / (r : ℝ)) < 1 - α := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hr0).mpr
    linarith only [(div_lt_iff₀ (sub_pos.mpr hb)).mp h]
  exact ⟨r, by exact_mod_cast hr3.le, by linarith only [hsmall]⟩

-- A fixed multiple of every fixed power of log is eventually dominated by n^β.
private theorem log_cost (A : ℝ) (m : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ n : ℕ in atTop, A * Real.log (n : ℝ) ^ m ≤ (n : ℝ) ^ β := by
  have h := (isLittleO_log_rpow_rpow_atTop (m : ℝ) hβ).const_mul_left A
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually h.eventuallyLE] with n hn
  change ‖A * Real.log (n : ℝ) ^ (m : ℝ)‖ ≤ ‖(n : ℝ) ^ β‖ at hn
  rw [Real.rpow_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) β),
    Real.norm_eq_abs] at hn
  exact (le_abs_self _).trans hn

private theorem fit_samples {n k A D α p : ℝ} {m : ℕ}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) (hwidth : k ≤ n ^ α)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hp : 0 ≤ p)
    (hcost : A * (D * 2) ^ m * Real.log n ^ m ≤ n ^ (1 - α * p)) :
    A * k ^ p * (D * Real.log (2 * k)) ^ m ≤ n := by
  have hn0 : 0 < n := by linarith only [hn]
  have hk0 := zero_lt_one.trans_le hk
  have h2 : 1 ≤ 2 * k := by linarith only [hk]
  have hlog : Real.log (2 * k) ≤ 2 * Real.log n := by
    calc
      _ ≤ Real.log (n ^ 2) := by
        apply Real.log_le_log (zero_lt_one.trans_le h2)
        rw [sq]
        exact mul_le_mul hn hkn hk0.le hn0.le
      _ = _ := by rw [Real.log_pow]; norm_num
  have hpow : k ^ p ≤ n ^ (α * p) := by
    rw [Real.rpow_mul hn0.le]
    exact Real.rpow_le_rpow hk0.le hwidth hp
  have hlog0 := mul_nonneg hD (Real.log_nonneg h2)
  calc
    _ ≤ A * n ^ (α * p) * (D * (2 * Real.log n)) ^ m :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow hA)
        (pow_le_pow_left₀ hlog0 (mul_le_mul_of_nonneg_left hlog hD) m)
        (pow_nonneg hlog0 _) (mul_nonneg hA (Real.rpow_nonneg hn0.le _))
    _ = n ^ (α * p) * (A * (D * 2) ^ m * Real.log n ^ m) := by
      rw [← mul_assoc D 2 (Real.log n), mul_pow]
      ring
    _ ≤ n ^ (α * p) * n ^ (1 - α * p) :=
      mul_le_mul_of_nonneg_left hcost (Real.rpow_nonneg hn0.le _)
    _ = n := by
      rw [← Real.rpow_add hn0, show α * p + (1 - α * p) = 1 by ring, Real.rpow_one]

/-- Choose the depth before the constants of the scalar construction are known.
For all sufficiently large n, the exact floored width passes its lower threshold
and the resulting sample count fits into the ambient n coordinates. -/
theorem power_size {α : ℝ} (ha : 0 < α) (hb : α < 1) :
    ∃ r : ℕ, 3 ≤ r ∧ ∀ (D : ℝ) (K : ℕ), 0 < D →
      ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
        let k := ⌊(n : ℝ) ^ α⌋₊
        K ≤ k ∧ 64 * ((r : ℝ) + 1) * (k : ℝ) ^ (1 + 3 / (r : ℝ)) *
          (D * Real.log (2 * (k : ℝ))) ^ (r + 1) ≤ (n : ℝ) := by
  obtain ⟨r, hr, hβ⟩ := choose_depth hb
  refine ⟨r, hr, ?_⟩
  intro D K hD
  have hlog := log_cost (64 * ((r : ℝ) + 1) * (D * 2) ^ (r + 1)) (r + 1) hβ
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((ht.eventually_ge_atTop (K : ℝ)).and hlog)
  refine ⟨max M 2, by omega, ?_⟩
  intro n hn
  obtain ⟨hMn, hn2⟩ := max_le_iff.mp hn
  obtain ⟨hK, hcost⟩ := hM n hMn
  obtain ⟨hk, hkn⟩ := floor_width ha hb (show 0 < n by omega)
  refine ⟨Nat.le_floor hK, ?_⟩
  exact fit_samples (α := α) (by exact_mod_cast hn2) (by exact_mod_cast hk)
    (by exact_mod_cast hkn) (Nat.floor_le (by positivity))
    (by positivity) hD.le (by positivity) hcost

end Pisier.Transfer
