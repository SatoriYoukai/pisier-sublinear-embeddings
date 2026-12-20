import Frame.Scalar

/-! Recover the phase and the two row actions from a flat scalar matrix. -/

namespace Pisier
open scoped Matrix

variable {ι ω : Type} [Fintype ι] {U : Matrix ω ι ℂ}

private theorem row_nonzero (t : ω) (i : ↥(supportRow U t)) : U t i ≠ 0 := by
  simpa [supportRow] using i.property

private theorem restrict_row {A : Type} [AddCommMonoid A] (U : Matrix ω ι ℂ)
    (t : ω) (g : ι → A) (hg : ∀ i, U t i = 0 → g i = 0) :
    (∑ i, g i) = ∑ i : supportRow U t, g i := by
  rw [Finset.sum_coe_sort]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro i _ hi
  apply hg
  simpa [supportRow] using hi

variable [Fintype ω] {b : ℕ} {ε : ℝ}

private theorem row_norm_sq (s : ScalarBounds U b ε) (t : ω) (i : ↥(supportRow U t)) :
    ‖U t i‖ ^ 2 = (b : ℝ)⁻¹ := by
  rw [s.flat t i (row_nonzero t i), inv_pow, Real.sq_sqrt (Nat.cast_nonneg b)]

theorem ScalarBounds.phase (s : ScalarBounds U b ε) (hb : 0 < b)
    (t : ω) (i : ↥(supportRow U t)) : ‖rowPhase U b t i‖ = 1 := by
  rw [rowPhase, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    s.flat t i (row_nonzero t i), mul_inv_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hb)).ne']

theorem ScalarBounds.signed_eq (_s : ScalarBounds U b ε) (hb : 0 < b)
    (f : ι → ℂ) (t : ω) :
    scalarMix (b : ℝ) (supportRow U) (rowPhase U b) f t = (U *ᵥ f) t := by
  have hn : Real.sqrt (b : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hb)).ne'
  rw [Matrix.mulVec_apply_eq_sum, restrict_row U t (fun i => U t i * f i)
    (by intro i hi; simp [hi])]
  simp only [scalarMix, rowPhase, smul_mul_assoc, ← Finset.smul_sum, inv_smul_smul₀ hn]

theorem ScalarBounds.mean_eq (s : ScalarBounds U b ε) (_hb : 0 < b)
    (f : ι → ℝ) (t : ω) :
    (∑ i, ‖U t i‖ ^ 2 * f i) = (b : ℝ)⁻¹ * ∑ i : supportRow U t, f i := by
  rw [restrict_row U t (fun i => ‖U t i‖ ^ 2 * f i) (by intro i hi; simp [hi])]
  simp only [row_norm_sq s t, Finset.mul_sum]

theorem ScalarBounds.mix_eq (s : ScalarBounds U b ε) (_hb : 0 < b)
    (f : ι → ℂ) (t : ω) :
    ‖(squaredModulus U *ᵥ f) t‖ ^ 2 =
      ((b : ℝ) ^ 2)⁻¹ * ‖∑ i : supportRow U t, f i‖ ^ 2 := by
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [squaredModulus, Matrix.of_apply]
  rw [restrict_row U t (fun i => ((‖U t i‖ ^ 2 : ℝ) : ℂ) * f i)
    (by intro i hi; simp [hi])]
  simp only [row_norm_sq s t]
  rw [← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]

end Pisier
