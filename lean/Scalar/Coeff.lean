import Scalar.Basic

/-! Coefficients of signed convolution and of the corresponding averaging operator. -/

noncomputable section
namespace Pisier.Scalar

variable {N b C : ℕ}

def coeff (x : Fin C → Row N b) (s : Bool) (c : Fin C) (i : Fin b) : ℂ :=
  if s then (Real.sqrt (b : ℝ))⁻¹ • spin (x c i).2
  else ((b : ℝ)⁻¹ : ℝ) • (1 : ℂ)

theorem coeff_norm (x : Fin C → Row N b) (c : Fin C) (i : Fin b) :
    ‖coeff x true c i‖ = (Real.sqrt (b : ℝ))⁻¹ := by
  have hu : ‖spin (x c i).2‖ = 1 := by
    unfold spin
    split <;> simp
  change ‖(Real.sqrt (b : ℝ))⁻¹ • spin (x c i).2‖ = _
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), hu, mul_one]

theorem coeff_norm_sq (x : Fin C → Row N b) (c : Fin C) (i : Fin b) :
    ‖coeff x true c i‖ ^ 2 = (b : ℝ)⁻¹ := by
  rw [coeff_norm, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

end Pisier.Scalar
