import Scalar.Coeff

/-! The Fourier multipliers with the two different normalizations. -/

namespace Pisier.Scalar
variable {N b C : ℕ} [NeZero N]

theorem signed_multiplier (x : Fin C → Row N b) (u : ZMod N) (c : Fin C) :
    ‖∑ i, coeff x true c i * chi u (x c i).1‖ ^ 2 = score b (wave true u) (x c) := by
  have eq : (∑ i, coeff x true c i * chi u (x c i).1) =
      (Real.sqrt (b : ℝ))⁻¹ • (∑ i, wave true u (x c i)) := by
    simp only [coeff, wave, if_true, Finset.smul_sum, smul_mul_assoc]
  rw [eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), score, inv_mul_eq_div]

theorem unsigned_multiplier (x : Fin C → Row N b) (u : ZMod N) (c : Fin C) :
    ‖∑ i, coeff x false c i * chi u (x c i).1‖ ^ 2 =
      score b (wave false u) (x c) / (b : ℝ) := by
  have eq : (∑ i, coeff x false c i * chi u (x c i).1) =
      (b : ℝ)⁻¹ • (∑ i, wave false u (x c i)) := by
    simp only [coeff, wave, Bool.false_eq_true, if_false, Finset.smul_sum, smul_mul_assoc]
  rw [eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg b)),
    mul_pow, inv_pow, score, inv_mul_eq_div, div_div, sq (b : ℝ)]

theorem unsigned_mean (x : Fin C → Row N b) (u : ZMod N) :
    avg (fun c => ‖∑ i, coeff x false c i * chi u (x c i).1‖ ^ 2) =
      avg (fun c => score b (wave false u) (x c)) / (b : ℝ) := by
  simp only [avg, unsigned_multiplier, ← Finset.sum_div]
  exact div_right_comm _ _ _

end Pisier.Scalar
