import Frame.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The exact number of coordinates and the paper's bound at the ceiling choice of b. -/

noncomputable section
namespace Pisier

def rowSize (k r : ℕ) : ℕ := ⌈(k : ℝ) ^ ((r : ℝ)⁻¹)⌉₊

/-- Both b ≤ k and k ≤ b^r hold, including the case k = 1. -/
theorem rowSize_spec {k r : ℕ} (hk : 0 < k) (hr : 0 < r) :
    0 < rowSize k r ∧ rowSize k r ≤ k ∧ k ≤ (rowSize k r) ^ r ∧
      (rowSize k r : ℝ) ≤ 2 * (k : ℝ) ^ ((r : ℝ)⁻¹) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  let x := (k : ℝ) ^ ((r : ℝ)⁻¹)
  have hx : 1 ≤ x := Real.one_le_rpow hk' (by positivity)
  have hxc : x ≤ (rowSize k r : ℝ) := Nat.le_ceil x
  have hpos : 0 < rowSize k r := Nat.cast_pos.mp (zero_lt_one.trans_le (hx.trans hxc))
  refine ⟨hpos, Nat.ceil_le.mpr ?_, ?_, ?_⟩
  · exact (Real.rpow_le_rpow_of_exponent_le hk' (inv_le_one_of_one_le₀ hr')).trans_eq
      (Real.rpow_one _)
  · have h := pow_le_pow_left₀ (zero_le_one.trans hx) hxc r
    dsimp only [x] at h
    rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hr.ne'] at h
    exact_mod_cast h
  · have h : (rowSize k r : ℝ) < x + 1 := Nat.ceil_lt_add_one (zero_le_one.trans hx)
    change (rowSize k r : ℝ) ≤ 2 * x
    linarith only [h, hx]

theorem sampleCount_le {k r b C : ℕ} {D : ℝ}
    (hk : 0 < k) (hb : (b : ℝ) ≤ 2 * (k : ℝ) ^ ((r : ℝ)⁻¹))
    (hc : (C : ℝ) ≤ D * Real.log (2 * (k : ℝ))) :
    (sampleCount k r b C : ℝ) ≤
      64 * ((r : ℝ) + 1) * (k : ℝ) ^ (1 + 3 / (r : ℝ)) *
        (D * Real.log (2 * (k : ℝ))) ^ (r + 1) := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hpow : (k : ℝ) ^ (1 + 3 / (r : ℝ)) =
      (k : ℝ) * ((k : ℝ) ^ ((r : ℝ)⁻¹)) ^ 3 := by
    rw [Real.rpow_add hk', Real.rpow_one, ← Real.rpow_mul_natCast hk'.le]
    congr 2
    push_cast
    ring
  rw [hpow]
  unfold sampleCount
  push_cast
  refine (mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hb 3) (by norm_num : (0:ℝ) ≤ 8))
      (by positivity : 0 ≤ (r : ℝ) + 1))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hc (r + 1))
      (Nat.cast_nonneg k)) (by positivity) (by positivity)).trans_eq ?_
  ring

end Pisier
