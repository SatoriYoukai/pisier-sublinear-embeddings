import Scalar.Basic

/-! A logarithmic integer sample size that dominates every frequency count. -/

noncomputable section
namespace Pisier.Scalar

private theorem level_count_lt {k C r t : ℕ} {l : ℝ}
    (hk : 1 < (k : ℝ)) (ht : t ≤ r)
    (hC : (C : ℝ) ≤ (2 * (k : ℝ)) ^ 2)
    (hlog : ((2 * r + 2 : ℕ) : ℝ) * Real.log (2 * (k : ℝ)) ≤ l * C / 2) :
    4 * ((k * C ^ t : ℕ) : ℝ) < Real.exp (l * C / 2) := by
  have hk0 := zero_lt_one.trans hk
  have hx : 0 < 2 * (k : ℝ) := by positivity
  have hbase : 4 * (k : ℝ) < (2 * (k : ℝ)) ^ 2 := by
    nlinarith only [mul_lt_mul_of_pos_right hk hk0]
  have hpow : (C : ℝ) ^ t ≤ ((2 * (k : ℝ)) ^ 2) ^ r := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg C) hC t).trans ?_
    exact pow_le_pow_right₀ (one_le_pow₀ (by linarith only [hk])) ht
  calc
    _ = 4 * (k : ℝ) * (C : ℝ) ^ t := by rw [Nat.cast_mul, Nat.cast_pow, mul_assoc]
    _ ≤ 4 * (k : ℝ) * ((2 * (k : ℝ)) ^ 2) ^ r :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ < (2 * (k : ℝ)) ^ 2 * ((2 * (k : ℝ)) ^ 2) ^ r :=
      mul_lt_mul_of_pos_right hbase (by positivity)
    _ = (2 * (k : ℝ)) ^ (2 * r + 2) := by
      rw [pow_add, pow_mul, mul_comm]
    _ = Real.exp (((2 * r + 2 : ℕ) : ℝ) * Real.log (2 * (k : ℝ))) := by
      rw [Real.exp_nat_mul, Real.exp_log hx]
    _ ≤ _ := Real.exp_le_exp.mpr hlog

/-- The slack in the leading square comes from k > 1. Thus the exponent
2r + 2 suffices even for the strict inequality at the last level. -/
theorem rounding (r : ℕ) {l : ℝ} (hl : 0 < l) :
    ∃ D : ℝ, 0 < D ∧ ∃ K : ℕ, 0 < K ∧ ∀ k : ℕ, K ≤ k →
      ∃ C : ℕ, 0 < C ∧ (C : ℝ) ≤ D * Real.log (2 * (k : ℝ)) ∧
        ∀ t : ℕ, t ≤ r → 4 * ((k * C ^ t : ℕ) : ℝ) < Real.exp (l * C / 2) := by
  let A := 2 * ((2 * r + 2 : ℕ) : ℝ) / l
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (max (A + 2) (Real.exp 1))
  have hKD : A + 2 < (K : ℝ) := (le_max_left _ _).trans_lt hK
  have hKe : Real.exp 1 < (K : ℝ) := (le_max_right _ _).trans_lt hK
  refine ⟨A + 2, by positivity, K, Nat.cast_pos.mp ((Real.exp_pos _).trans hKe), ?_⟩
  intro k hk
  have hKk : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : 1 < (k : ℝ) := by linarith only [hA, hKD, hKk]
  have hx : 0 < 2 * (k : ℝ) := by linarith only [hk1]
  let L := Real.log (2 * (k : ℝ))
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le hx).mpr (by linarith only [hk1, hKk, hKe])
  have hL0 := zero_lt_one.trans_le hL
  let C := ⌈A * L⌉₊
  have hC : 0 < C := Nat.ceil_pos.mpr (mul_pos hA hL0)
  have hupper : (C : ℝ) ≤ (A + 2) * L := by
    have hc : (C : ℝ) < A * L + 1 := Nat.ceil_lt_add_one (mul_pos hA hL0).le
    linarith only [hc, hL]
  have hsq : (C : ℝ) ≤ (2 * (k : ℝ)) ^ 2 := by
    have h1 : A + 2 ≤ 2 * (k : ℝ) := by linarith only [hKD, hKk, hk1]
    have h2 : L ≤ 2 * (k : ℝ) := by
      unfold L
      linarith only [Real.log_le_sub_one_of_pos hx]
    rw [sq]
    exact hupper.trans (mul_le_mul h1 h2 hL0.le hx.le)
  refine ⟨C, hC, hupper, fun t ht => level_count_lt hk1 ht hsq ?_⟩
  have hlower : A * L ≤ (C : ℝ) := Nat.le_ceil _
  calc
    _ = l * (A * L) / 2 := by
      unfold A L
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlower hl.le) (by norm_num)

end Pisier.Scalar
