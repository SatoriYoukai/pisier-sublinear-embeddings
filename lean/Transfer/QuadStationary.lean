import Transfer.Basic
import Mathlib.Algebra.QuadraticDiscriminant

/-! Stationarity of a weighted row-column quadratic form, using real lines only. -/

noncomputable section
namespace Pisier.Transfer
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {ι d : Type} [Fintype ι] [Fintype d]

private theorem quad_row_entry (P : Matrix d d ℂ) (hp : Pᴴ = P)
    (X D : Matrix d d ℂ) (r : ℝ) :
    (P * ((X + r • D) * (X + r • D)ᴴ)).trace.re =
      (P * (X * Xᴴ)).trace.re + 2 * r * (P * X * Dᴴ).trace.re +
        r ^ 2 * (P * (D * Dᴴ)).trace.re := by
  have hs : (P * D * Xᴴ).trace.re = (P * X * Dᴴ).trace.re := by
    have h := trace_conjTranspose (P * X * Dᴴ)
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hp,
      ← Matrix.mul_assoc, trace_mul_cycle] at h
    rw [h, Complex.star_def, Complex.conj_re]
  simp only [conjTranspose_add, conjTranspose_smul, star_trivial, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, trace_add,
    trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul, hs]
  ring

private theorem quad_col_entry (Q : Matrix d d ℂ) (hq : Qᴴ = Q)
    (X D : Matrix d d ℂ) (r : ℝ) :
    (Q * ((X + r • D)ᴴ * (X + r • D))).trace.re =
      (Q * (Xᴴ * X)).trace.re + 2 * r * (X * Q * Dᴴ).trace.re +
        r ^ 2 * (Q * (Dᴴ * D)).trace.re := by
  have hs : (Q * Xᴴ * D).trace.re = (X * Q * Dᴴ).trace.re := by
    have h := trace_conjTranspose (Q * Xᴴ * D)
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hq,
      ← Matrix.mul_assoc] at h
    rw [trace_mul_cycle X Q Dᴴ, h, Complex.star_def, Complex.conj_re]
  have h : Xᴴ + r • Dᴴ = (X + r • D)ᴴ := by
    rw [conjTranspose_add, conjTranspose_smul, star_trivial]
  simpa only [h, conjTranspose_conjTranspose, hs] using quad_row_entry Q hq Xᴴ Dᴴ r

private theorem quad_row_shift (P : Matrix d d ℂ) (hp : Pᴴ = P)
    (U D : ι → Matrix d d ℂ) (r : ℝ) :
    (P * row (U + r • D)).trace.re =
      (P * row U).trace.re + 2 * r * (∑ i, (P * U i * (D i)ᴴ).trace.re) +
        r ^ 2 * (P * row D).trace.re := by
  simp only [row, Pi.add_apply, Pi.smul_apply, Matrix.mul_sum, trace_sum, Complex.re_sum]
  simp only [quad_row_entry P hp, Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem quad_col_shift (Q : Matrix d d ℂ) (hq : Qᴴ = Q)
    (V D : ι → Matrix d d ℂ) (r : ℝ) :
    (Q * col (V + r • D)).trace.re =
      (Q * col V).trace.re + 2 * r * (∑ i, (V i * Q * (D i)ᴴ).trace.re) +
        r ^ 2 * (Q * col D).trace.re := by
  simp only [col, Pi.add_apply, Pi.smul_apply, Matrix.mul_sum, trace_sum, Complex.re_sum]
  simp only [quad_col_entry Q hq, Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem quad_linear_eq {a b x y e f : ℝ}
    (h : ∀ r : ℝ, a + b ≤ (a + 2 * r * x + r ^ 2 * e) +
      (b + 2 * (-r) * y + (-r) ^ 2 * f)) : x = y := by
  have hh : ∀ r : ℝ, 0 ≤ (e + f) * (r * r) + (2 * (x - y)) * r + 0 := by
    intro r
    linarith only [h r]
  have hd := discrim_le_zero hh
  rw [discrim, mul_zero, sub_zero] at hd
  have hz := sq_eq_zero_iff.mp (le_antisymm hd (sq_nonneg _))
  linarith only [hz]

/- In the direction D = PU - VQ the difference of the two linear coefficients
is exactly the sum of the squared Hilbert--Schmidt norms of the Dᵢ. -/
theorem quad_stationary (P Q : Matrix d d ℂ) (hp : Pᴴ = P) (hq : Qᴴ = Q)
    (Z U : ι → Matrix d d ℂ)
    (hmin : ∀ W, (P * row U).trace.re + (Q * col (Z - U)).trace.re ≤
      (P * row W).trace.re + (Q * col (Z - W)).trace.re) :
    ∀ i, P * U i = (Z - U) i * Q := by
  let V := Z - U
  let D : ι → Matrix d d ℂ := fun i => P * U i - V i * Q
  have he : (∑ i, (P * U i * (D i)ᴴ).trace.re) =
      ∑ i, (V i * Q * (D i)ᴴ).trace.re := by
    apply quad_linear_eq (a := (P * row U).trace.re) (b := (Q * col V).trace.re)
      (e := (P * row D).trace.re) (f := (Q * col D).trace.re)
    intro r
    have h := hmin (U + r • D)
    have hv : Z - (U + r • D) = V + (-r) • D := by
      rw [sub_add_eq_sub_sub, neg_smul, ← sub_eq_add_neg]
    rw [hv, quad_row_shift P hp, quad_col_shift Q hq] at h
    exact h
  have hz : ∑ i, hs (D i) = 0 := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at he
    refine Eq.trans (Finset.sum_congr rfl ?_) he
    intro i _
    change ((P * U i - V i * Q) * (D i)ᴴ).trace.re = _
    rw [Matrix.sub_mul, trace_sub, Complex.sub_re]
  intro i
  have hi : hs (D i) = 0 :=
    congrFun ((Fintype.sum_eq_zero_iff_of_nonneg (fun j => hs_nonneg (D j))).mp hz) i
  rw [← sub_eq_zero]
  change D i = 0
  apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
  exact Complex.ext hi
    (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose (D i)).trace_nonneg).2.symm

end Pisier.Transfer
