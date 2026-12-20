import Transfer.Basic

/-! Hilbert--Schmidt control of the Sylvester map on two spectral bands. -/

namespace Pisier.Transfer
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]

-- The upper bound may be squared because both factors are functions of AP and P.
private theorem band_square {A P : Matrix d d ℂ} {u v : ℝ}
    (hp : Band A P u v) (ha : 0 ≤ A) (hv : 0 ≤ v) :
    A * P * (A * P) ≤ (v ^ 2) • P := by
  have hp0 : 0 ≤ P := by
    have h := (posSemidef_self_mul_conjTranspose P).nonneg
    rwa [hp.adj, hp.idem] at h
  have hap : 0 ≤ A * P := Commute.mul_nonneg ha hp0 hp.comm
  have hr : A * P * P = A * P := by rw [Matrix.mul_assoc, hp.idem]
  have hl : P * (A * P) = A * P := by rw [← Matrix.mul_assoc, ← hp.comm, hr]
  have hc : Commute (A * P) (v • P - A * P) := by
    change A * P * (v • P - A * P) = (v • P - A * P) * (A * P)
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hr, hl]
  have h := Commute.mul_nonneg hap (sub_nonneg.mpr hp.high) hc
  rw [Matrix.mul_sub, Matrix.mul_smul, hr, sub_nonneg] at h
  have h' := (Matrix.le_iff.mp hp.high).smul hv
  rw [smul_sub, smul_smul, ← sq] at h'
  exact h.trans (Matrix.le_iff.mpr h')

private theorem band_left {A P W : Matrix d d ℂ} {u v : ℝ}
    (hp : Band A P u v) (ha : 0 ≤ A) (hv : 0 ≤ v) (hw : P * W = W) :
    hs (A * W) ≤ v ^ 2 * hs W := by
  have hadj : (A * P)ᴴ = A * P := by
    rw [conjTranspose_mul, hp.adj, ha.posSemidef.isHermitian.eq, hp.comm]
  have h1 : A * P * W = A * W := by rw [Matrix.mul_assoc, hw]
  have h2 : Wᴴ * (A * P) = (A * W)ᴴ := by
    rw [← h1, conjTranspose_mul, hadj]
  have lhs : Wᴴ * (A * P * (A * P)) * W = (A * W)ᴴ * (A * W) := by
    rw [← Matrix.mul_assoc Wᴴ, h2, Matrix.mul_assoc, h1]
  have rhs : Wᴴ * ((v ^ 2) • P) * W = (v ^ 2) • (Wᴴ * W) := by
    rw [Matrix.mul_assoc, Matrix.smul_mul, hw, Matrix.mul_smul]
  have ht := ((Matrix.le_iff.mp (band_square hp ha hv)).conjTranspose_mul_mul_same W).trace_nonneg
  rw [Matrix.mul_sub, Matrix.sub_mul, rhs, lhs, trace_sub, sub_nonneg, trace_smul] at ht
  rw [← hs_adj (A * W), ← hs_adj W]
  simpa only [hs, conjTranspose_conjTranspose, Complex.smul_re, smul_eq_mul] using
    (Complex.le_def.mp ht).1

omit [DecidableEq d] in
private theorem band_sum_le (X Y : Matrix d d ℂ) :
    hs (X + Y) ≤ 2 * (hs X + hs Y) := by
  have hn : hs (-Y) = hs Y := by simp only [hs_eq_sum, Matrix.neg_apply, norm_neg]
  have h := hs_nonneg (X - Y)
  rw [hs_sub_expand] at h
  rw [← sub_neg_eq_add, hs_sub_expand, hn, conjTranspose_neg, Matrix.mul_neg, trace_neg,
    Complex.neg_re]
  linarith only [h]

/-- Both sides of W are supported on bands with the same upper endpoint v. -/
theorem band_hs [Nonempty d] {A B P Q W : Matrix d d ℂ} {u v : ℝ}
    (hp : Band A P u v) (hq : Band B Q 0 v) (hu : 0 < u) (huv : u ≤ v)
    (hw : P * W = W) (hw' : W * Q = W) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    hs (A * W + W * B) ≤ 4 * v ^ 2 * hs W := by
  have hv := hu.le.trans huv
  have hl := band_left hp ha hv hw
  have hwq : Q * Wᴴ = Wᴴ := by
    simpa only [conjTranspose_mul, hq.adj] using congrArg Matrix.conjTranspose hw'
  have hr : hs (W * B) ≤ v ^ 2 * hs W := by
    rw [← hs_adj (W * B), conjTranspose_mul, hb.posSemidef.isHermitian.eq, ← hs_adj W]
    exact band_left hq hb hv hwq
  refine (band_sum_le _ _).trans ?_
  linarith only [hl, hr]

end Pisier.Transfer
