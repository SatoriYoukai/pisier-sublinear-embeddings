import Pisier.Basic

/-! Minimum Hilbert--Schmidt error of clipping in left singular coordinates. -/

noncomputable section
namespace Pisier
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {m n : Type} [Fintype n]

private theorem row_norm_sq (M : Matrix m n ℂ) (i : m) :
    ‖(WithLp.toLp 2 (M i) : EuclideanSpace ℂ n)‖ ^ 2 = ((M * Mᴴ) i i).re := by
  simp only [EuclideanSpace.norm_sq_eq, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem nearest_vector (x w : EuclideanSpace ℂ n) (c H : ℝ)
    (hw : ‖w‖ ≤ H) (hc : c * ‖x‖ = min ‖x‖ H) :
    ‖x - c • x‖ ≤ ‖x - w‖ := by
  have he : x - c • x = (1 - c) • x := by rw [sub_smul, one_smul]
  have hd : (1 - c) * ‖x‖ = ‖x‖ - min ‖x‖ H := by rw [sub_mul, one_mul, hc]
  rw [he, norm_smul, Real.norm_eq_abs, ← abs_of_nonneg (norm_nonneg x), ← abs_mul,
    hd, abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
  rcases le_total ‖x‖ H with h | h
  · rw [min_eq_left h, sub_self]
    exact norm_nonneg _
  · rw [min_eq_right h]
    exact (sub_le_sub_left hw _).trans (norm_sub_norm_le x w)

variable [Fintype m] [DecidableEq m]

/-- A Gram upper bound on the competitor bounds every row norm by H.
In singular coordinates the clipped matrix minimizes each row error separately.
The multiplier on a zero row can be arbitrary. -/
theorem nearest_rows (R : Matrix m n ℂ) (s c : m → ℝ) {H : ℝ}
    (hH : 0 ≤ H) (hs0 : ∀ i, 0 ≤ s i)
    (hR : R * Rᴴ = diagonal (fun i => ((s i ^ 2 : ℝ) : ℂ)))
    (hc : ∀ i, c i * s i = min (s i) H)
    (W : Matrix m n ℂ) (hW : W * Wᴴ ≤ H ^ 2 • (1 : Matrix m m ℂ)) :
    hs (R - diagonal (fun i => (c i : ℂ)) * R) ≤ hs (R - W) := by
  rw [hs_eq_sum, hs_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  let x : EuclideanSpace ℂ n := WithLp.toLp 2 (R i)
  let w : EuclideanSpace ℂ n := WithLp.toLp 2 (W i)
  have hx : ‖x‖ = s i := by
    apply (sq_eq_sq₀ (norm_nonneg _) (hs0 i)).mp
    dsimp only [x]
    rw [row_norm_sq R i, hR, diagonal_apply_eq, Complex.ofReal_re]
  have hw : ‖w‖ ≤ H := by
    apply (sq_le_sq₀ (norm_nonneg _) hH).mp
    have hii := (Matrix.le_iff.mp hW).diag_nonneg (i := i)
    rw [Matrix.sub_apply, sub_nonneg] at hii
    dsimp only [w]
    rw [row_norm_sq W i]
    simpa only [Matrix.smul_apply, Matrix.one_apply_eq, Complex.smul_re,
      Complex.one_re, smul_eq_mul, mul_one] using (Complex.le_def.mp hii).1
  have h := nearest_vector x w (c i) H hw (by rw [hx, hc])
  have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
  simpa only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, PiLp.smul_apply, x, w,
    Complex.real_smul, Matrix.sub_apply, Matrix.diagonal_mul] using hsq

end Pisier
