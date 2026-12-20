import Transfer.Regular

/-! A supporting affine bound for the regularized trace of a square root. -/

noncomputable section
namespace Pisier.Transfer
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {ι d : Type} [Fintype ι] [Fintype d]

theorem quad_row_psd (U : ι → Matrix d d ℂ) : (row U).PosSemidef :=
  Matrix.posSemidef_sum _ fun _ _ => posSemidef_self_mul_conjTranspose _

theorem quad_col_psd (V : ι → Matrix d d ℂ) : (col V).PosSemidef :=
  Matrix.posSemidef_sum _ fun _ _ => posSemidef_conjTranspose_mul_self _

variable [DecidableEq d] {t : ℝ}

omit [Fintype d] in
theorem quad_regular_pos (ht : 0 < t) {G : Matrix d d ℂ} (hg : G.PosSemidef) :
    (G + t • (1 : Matrix d d ℂ)).PosDef := by
  apply Matrix.PosDef.posSemidef_add hg
  rw [← diagonal_one, ← diagonal_smul, posDef_diagonal_iff]
  intro i
  rw [Pi.smul_apply, Complex.real_smul, mul_one, Complex.zero_lt_real]
  exact ht

theorem quad_root_pos (ht : 0 < t) {G : Matrix d d ℂ} (hg : G.PosSemidef) :
    (CFC.sqrt (G + t • (1 : Matrix d d ℂ))).PosDef := by
  have hp := quad_regular_pos ht hg
  apply (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).posDef_iff_isUnit.mpr
  exact (CFC.isUnit_sqrt_iff _ hp.posSemidef.nonneg).mpr hp.isUnit

/- Expand the nonnegative trace of (P-Q)ᴴ P⁻¹ (P-Q), where Q is the positive
square root of M. Cyclicity of the trace gives the last term without commutation. -/
theorem quad_trace_bound {P M : Matrix d d ℂ} (hp : P.PosDef) (hm : M.PosSemidef) :
    2 * (CFC.sqrt M).trace.re ≤ P.trace.re + (P⁻¹ * M).trace.re := by
  let Q := CFC.sqrt M
  have hQ : Qᴴ = Q := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).1.eq
  have hQQ : Q * Q = M := CFC.sqrt_mul_sqrt_self _ hm.nonneg
  have hu := P.isUnit_iff_isUnit_det.mp hp.isUnit
  have h := (Complex.nonneg_iff.mp
    (hp.inv.posSemidef.conjTranspose_mul_mul_same (P - Q)).trace_nonneg).1
  rw [conjTranspose_sub, hp.isHermitian.eq, hQ, Matrix.sub_mul, P.mul_nonsing_inv hu,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, P.nonsing_inv_mul_cancel_right Q hu,
    trace_sub, trace_sub, trace_sub, trace_mul_cycle Q P⁻¹ Q, hQQ, trace_mul_comm M P⁻¹,
    Complex.sub_re, Complex.sub_re, Complex.sub_re] at h
  change 2 * Q.trace.re ≤ _
  linarith only [h]

private theorem quad_tangent (ht : 0 < t) {G H : Matrix d d ℂ}
    (hg : G.PosSemidef) (hh : H.PosSemidef) :
    let P := CFC.sqrt (G + t • (1 : Matrix d d ℂ))
    2 * (CFC.sqrt (H + t • (1 : Matrix d d ℂ))).trace.re ≤
      2 * P.trace.re + (P⁻¹ * H).trace.re - (P⁻¹ * G).trace.re := by
  intro P
  have hp : P.PosDef := quad_root_pos ht hg
  have hsq : P * P = G + t • (1 : Matrix d d ℂ) :=
    CFC.sqrt_mul_sqrt_self _ (quad_regular_pos ht hg).posSemidef.nonneg
  have he : (P⁻¹ * (G + t • (1 : Matrix d d ℂ))).trace.re = P.trace.re := by
    rw [← hsq, P.nonsing_inv_mul_cancel_left P (P.isUnit_iff_isUnit_det.mp hp.isUnit)]
  have h := quad_trace_bound hp (quad_regular_pos ht hh).posSemidef
  rw [Matrix.mul_add, trace_add, Complex.add_re] at he h
  linarith only [he, h]

/-- At a minimizing split, freeze the two inverse square roots. The split
then minimizes a quadratic functional with those same fixed weights. -/
theorem quad_weight_min (ht : 0 < t) (Z U : ι → Matrix d d ℂ)
    (hmin : ∀ V, cost t Z U ≤ cost t Z V) (W : ι → Matrix d d ℂ) :
    ((rroot t U)⁻¹ * row U).trace.re + ((croot t (Z - U))⁻¹ * col (Z - U)).trace.re ≤
      ((rroot t U)⁻¹ * row W).trace.re + ((croot t (Z - U))⁻¹ * col (Z - W)).trace.re := by
  have hr := quad_tangent ht (quad_row_psd U) (quad_row_psd W)
  have hc := quad_tangent ht (quad_col_psd (Z - U)) (quad_col_psd (Z - W))
  have hm := hmin W
  unfold cost rroot croot at hm
  unfold rroot croot
  dsimp only at hr hc
  linarith only [hr, hc, hm]

end Pisier.Transfer
