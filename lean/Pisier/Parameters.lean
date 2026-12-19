import Pisier.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Scalar estimates for the layer iteration with cutoff ratio 2 / √b. -/

noncomputable section
namespace Pisier

def parGamma (r : ℕ) : ℝ := (2 : ℝ) ^ r

def parE (r : ℕ) : ℝ := 1 / (((r : ℝ) + 1) * parGamma r ^ 2)

def parSigma (r : ℕ) : ℝ := Real.sqrt (parE r) / (100 * parGamma r ^ 2)

def parEps (r : ℕ) : ℝ := parSigma r ^ 4 / (2 * parGamma r)

def parL (r b : ℕ) : ℝ := 2 * parGamma r / parSigma r ^ 2 * Real.sqrt (b : ℝ)

def parH (k b t : ℕ) : ℝ :=
  (2 : ℝ) ^ t * Real.sqrt (k : ℝ) / (Real.sqrt (b : ℝ)) ^ t

theorem parGamma_ge_one (r : ℕ) : 1 ≤ parGamma r :=
  one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

theorem parGamma_pos (r : ℕ) : 0 < parGamma r :=
  zero_lt_one.trans_le (parGamma_ge_one r)

theorem parE_pos (r : ℕ) : 0 < parE r := by
  unfold parE parGamma
  positivity

theorem parSigma_pos (r : ℕ) : 0 < parSigma r :=
  div_pos (Real.sqrt_pos.mpr (parE_pos r))
    (mul_pos (by norm_num) (pow_pos (parGamma_pos r) 2))

theorem parEps_pos (r : ℕ) : 0 < parEps r :=
  div_pos (pow_pos (parSigma_pos r) 4) (mul_pos (by norm_num) (parGamma_pos r))

theorem parSigma_le_one (r : ℕ) : parSigma r ≤ 1 := by
  have hG : 1 ≤ parGamma r ^ 2 := one_le_pow₀ (parGamma_ge_one r)
  have hd : 1 ≤ ((r : ℝ) + 1) * parGamma r ^ 2 :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg r)) hG
  have he : parE r ≤ 1 := by
    rw [parE, div_le_iff₀ (zero_lt_one.trans_le hd), one_mul]
    exact hd
  have hc : 1 ≤ 100 * parGamma r ^ 2 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) hG
  rw [parSigma, div_le_iff₀ (zero_lt_one.trans_le hc), one_mul]
  exact (Real.sqrt_le_one.mpr he).trans hc

/-- The scale in the fourth-moment bound is independent of the row size. -/
theorem parL_sq_div (r b : ℕ) (hb : 0 < b) :
    parL r b ^ 2 / (b : ℝ) = (2 * parGamma r / parSigma r ^ 2) ^ 2 := by
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [parL, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_div_cancel_right₀ _ hb'.ne']

/-- The two overlap contributions are σ⁴/2 and σ⁴/4. -/
theorem parDelta_eq (r b : ℕ) (hb : 0 < b) :
    parEps r * parGamma r + (b : ℝ) * (parGamma r / parL r b) ^ 2 =
      3 * parSigma r ^ 4 / 4 := by
  have hg := (parGamma_pos r).ne'
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have h₁ : parEps r * parGamma r = parSigma r ^ 4 / 2 := by
    rw [parEps, div_mul_eq_div_div, div_mul_cancel₀ _ hg]
  have h₂ : (b : ℝ) * (parGamma r / parL r b) ^ 2 = parSigma r ^ 4 / 4 := by
    rw [parL, div_mul_eq_div_div, div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      mul_div_cancel₀ _ hb'.ne', div_div_eq_mul_div, mul_comm 2 (parGamma r),
      mul_div_mul_left _ _ hg]
    ring
  rw [h₁, h₂]
  ring

theorem parDelta_le_fourth (r b : ℕ) (hb : 0 < b) :
    parEps r * parGamma r + (b : ℝ) * (parGamma r / parL r b) ^ 2 ≤ parSigma r ^ 4 := by
  rw [parDelta_eq r b hb]
  linarith only [pow_nonneg (parSigma_pos r).le 4]

theorem parH_zero (k b : ℕ) : parH k b 0 = Real.sqrt (k : ℝ) := by
  simp [parH]

theorem parH_sq (k b t : ℕ) :
    parH k b t ^ 2 = (4 : ℝ) ^ t * (k : ℝ) / (b : ℝ) ^ t := by
  rw [parH, div_pow, mul_pow, pow_right_comm (2 : ℝ) t 2,
    pow_right_comm (Real.sqrt (b : ℝ)) t 2, Real.sq_sqrt (Nat.cast_nonneg k),
    Real.sq_sqrt (Nat.cast_nonneg b)]
  norm_num

theorem parH_step (k b t : ℕ) :
    4 * parH k b t ^ 2 / (b : ℝ) = parH k b (t + 1) ^ 2 := by
  rw [parH_sq, parH_sq, pow_succ, pow_succ, div_mul_eq_div_div]
  ring

theorem parH_last (r k b : ℕ) (hb : 0 < b) (hkb : k ≤ b ^ r) :
    parH k b r ≤ parL r b := by
  have hg := parGamma_pos r
  have hs := parSigma_pos r
  have hb₁ : 1 ≤ b := hb
  have hb' : 1 ≤ Real.sqrt (b : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hb₁)
  have hk' : Real.sqrt (k : ℝ) ≤ Real.sqrt (b : ℝ) ^ r := by
    rw [Real.sqrt_le_iff, pow_right_comm, Real.sq_sqrt (Nat.cast_nonneg b)]
    exact ⟨pow_nonneg (Real.sqrt_nonneg _) _, by exact_mod_cast hkb⟩
  have h₁ : parH k b r ≤ parGamma r := by
    rw [parH, div_le_iff₀ (pow_pos (zero_lt_one.trans_le hb') r)]
    exact mul_le_mul_of_nonneg_left hk' hg.le
  have h₂ : parGamma r ≤ 2 * parGamma r / parSigma r ^ 2 := by
    rw [le_div_iff₀ (pow_pos hs 2)]
    have hu : parSigma r ^ 2 ≤ 1 := pow_le_one₀ hs.le (parSigma_le_one r)
    calc
      _ ≤ parGamma r * 1 := mul_le_mul_of_nonneg_left hu hg.le
      _ ≤ _ := by linarith only [hg]
  exact (h₁.trans h₂).trans (le_mul_of_one_le_right (hg.le.trans h₂) hb')

theorem parError_lt (r : ℕ) :
    4 * ((2 : ℝ) ^ r - 1) * parSigma r + parSigma r < Real.sqrt (parE r) := by
  have hg := parGamma_pos r
  have hc : 4 * (parGamma r - 1) + 1 < 100 * parGamma r ^ 2 := by
    nlinarith only [sq_nonneg (parGamma r - 1), parGamma_ge_one r]
  calc
    _ = (4 * (parGamma r - 1) + 1) * parSigma r := by unfold parGamma; ring
    _ < 100 * parGamma r ^ 2 * parSigma r := mul_lt_mul_of_pos_right hc (parSigma_pos r)
    _ = Real.sqrt (parE r) := mul_div_cancel₀ (Real.sqrt (parE r))
      (mul_pos (by norm_num : (0 : ℝ) < 100) (pow_pos hg 2)).ne'

/-- All scalar hypotheses for the iteration. The row size may be any
positive integer with b^r ≥ k, so the ceiling choice is not needed here. -/
theorem parameters (r k b : ℕ) (hr : 0 < r) (hk : 0 < k) (hb : 0 < b)
    (hkb : k ≤ b ^ r) :
    1 ≤ parGamma r ∧ 0 < parE r ∧ 0 < parSigma r ∧ 0 < parL r b ∧
    parEps r * parGamma r + (b : ℝ) * (parGamma r / parL r b) ^ 2 ≤ parSigma r ^ 2 ∧
    (∀ t : ℕ, 0 ≤ parH k b t) ∧
    (∀ t : ℕ, 4 * parH k b t ^ 2 / (b : ℝ) ≤ parH k b (t + 1) ^ 2) ∧
    parH k b r ≤ parL r b ∧
    4 * ((2 : ℝ) ^ r - 1) * parSigma r + parSigma r < Real.sqrt (parE r) := by
  have hG : 1 < parGamma r := one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) hr.ne'
  have hs := parSigma_pos r
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  refine ⟨hG.le, parE_pos r, hs, ?_, ?_, ?_, fun t => (parH_step k b t).le,
    parH_last r k b hb hkb, parError_lt r⟩
  · exact mul_pos (div_pos (mul_pos (by norm_num) (parGamma_pos r)) (pow_pos hs 2))
      (Real.sqrt_pos.mpr hb')
  · exact (parDelta_le_fourth r b hb).trans
      (pow_le_pow_of_le_one hs.le (parSigma_le_one r) (by decide : 2 ≤ 4))
  · intro t
    have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    exact (div_pos (mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) t)
      (Real.sqrt_pos.mpr hk')) (pow_pos (Real.sqrt_pos.mpr hb') t)).le

end Pisier
