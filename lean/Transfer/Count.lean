import Transfer.CountProject
import Transfer.CountSpectrum

/-! Nuclear norm of a two-sided compression from the uncompressed singular count. -/

noncomputable section
namespace Pisier.Transfer
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]

omit [DecidableEq d] in
/-- Right multiplication by an orthogonal projection contracts Hilbert--Schmidt energy. -/
theorem count_contract (A P : Matrix d d ℂ) (hp : Pᴴ = P) (hi : P * P = P) :
    hs (A * P) ≤ hs A := by
  have h := hs_nonneg (A - A * P)
  rw [hs_sub_expand] at h
  have he : hs (A * P) = (A * (A * P)ᴴ).trace.re := by
    rw [hs, conjTranspose_mul, hp, Matrix.mul_assoc A P (P * Aᴴ),
      ← Matrix.mul_assoc P P, hi]
  rw [← he] at h
  linarith only [h]

private theorem count_low (A L : Matrix d d ℂ) {v : ℝ}
    (hl : L * Lᴴ ≤ v ^ 2 • (1 : Matrix d d ℂ)) :
    hs (A * L) ≤ v ^ 2 * hs A := by
  have h := (Complex.nonneg_iff.mp
    ((Matrix.le_iff.mp hl).mul_mul_conjTranspose_same A).trace_nonneg).1
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    trace_sub, trace_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul, sub_nonneg] at h
  rw [hs, hs, conjTranspose_mul, ← Matrix.mul_assoc (A * L) Lᴴ Aᴴ, Matrix.mul_assoc A L Lᴴ]
  exact h

-- After removing the range of PR, the high singular part vanishes exactly.
private theorem count_remainder {E R P Q D : Matrix d d ℂ} {v : ℝ}
    (he : Eᴴ = E) (hi : E * E = E) (hq : Qᴴ = Q) (hj : Q * Q = Q)
    (hk : (1 - E) * (P * R) = 0)
    (hl : ((1 - R) * D) * ((1 - R) * D)ᴴ ≤ v ^ 2 • (1 : Matrix d d ℂ)) :
    hs ((1 - E) * (P * D * Q)) ≤ v ^ 2 * hs P := by
  let A := (1 - E) * P
  have ha : hs A ≤ hs P := by
    have h₁ : (1 - E)ᴴ = 1 - E := by rw [conjTranspose_sub, conjTranspose_one, he]
    have h₂ : (1 - E) * (1 - E) = 1 - E := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hi, sub_self, sub_zero]
    unfold A
    rw [← hs_adj, conjTranspose_mul, h₁]
    exact (count_contract Pᴴ (1 - E) h₁ h₂).trans_eq (hs_adj P)
  have hzero : A * R = 0 := by
    unfold A
    rw [Matrix.mul_assoc, hk]
  have har : A * (1 - R) = A := by
    rw [Matrix.mul_sub, Matrix.mul_one, hzero, sub_zero]
  have heq : (1 - E) * (P * D * Q) = (A * ((1 - R) * D)) * Q := by
    rw [← Matrix.mul_assoc A (1 - R) D, har, ← Matrix.mul_assoc (1 - E) (P * D) Q,
      ← Matrix.mul_assoc (1 - E) P D]
  rw [heq]
  exact (count_contract _ Q hq hj).trans
    ((count_low A _ hl).trans (mul_le_mul_of_nonneg_left ha (sq_nonneg v)))

/-- Bound the low part by v times the left projection rank. Only singular values of
D strictly larger than v contribute to the dimension in the second term. -/
theorem nuclear_compress {P Q : Matrix d d ℂ} (hp : Pᴴ = P) (hi : P * P = P)
    (hq : Qᴴ = Q) (hj : Q * Q = Q) (D : Matrix d d ℂ) {v : ℝ} (hv : 0 < v) :
    nuclear (P * D * Q) ≤ v * P.trace.re + Real.sqrt (count D v * hs (P * D * Q)) := by
  obtain ⟨R, _, hR, ht, hl⟩ := count_spectral_cut D v
  obtain ⟨E, he, hei, htr, hk⟩ := count_product_support P R hR
  have hx : P * (P * D * Q) = P * D * Q := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hi]
  have hhigh : hs E ≤ count D v := by
    rw [count_hs_projection he hei]
    exact htr.trans_eq ht
  have hlow := count_remainder he hei hq hj hk hl
  refine (count_trace_parts hp hx E).trans ?_
  rw [add_comm (v * P.trace.re), ← count_hs_projection hp hi]
  refine add_le_add (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hhigh (hs_nonneg _))) ?_
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg hv.le (hs_nonneg P), ?_⟩
  exact (mul_le_mul_of_nonneg_left hlow (hs_nonneg P)).trans_eq (by ring)

end Pisier.Transfer
