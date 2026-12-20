import Transfer.QuadRoot
import Transfer.QuadStationary

/-! Recover the smooth row-column factorization from a minimizing split. -/

noncomputable section
namespace Pisier.Transfer
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {ι d : Type} [Fintype ι] [Fintype d]

private theorem quad_row_identity (A : Matrix d d ℂ) (ha : Aᴴ = A)
    (U X : ι → Matrix d d ℂ) (h : ∀ i, U i = A * X i) :
    row U = A * row X * A := by
  unfold row
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h i, conjTranspose_mul, ha]
  simp only [Matrix.mul_assoc]

private theorem quad_col_identity (B : Matrix d d ℂ) (hb : Bᴴ = B)
    (V X : ι → Matrix d d ℂ) (h : ∀ i, V i = X i * B) :
    col V = B * col X * B := by
  unfold col
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h i, conjTranspose_mul, hb]
  simp only [Matrix.mul_assoc]

variable [DecidableEq d] {t : ℝ}

/- Conjugating I-G by the invertible positive matrix P gives exactly t I. -/
private theorem quad_contract (ht : 0 < t) {P G : Matrix d d ℂ} (hp : P.PosDef)
    (h : P * G * P = P * P - t • (1 : Matrix d d ℂ)) : G ≤ 1 := by
  apply Matrix.le_iff.mpr
  apply hp.isUnit.posSemidef_star_left_conjugate_iff.mp
  rw [star_eq_conjTranspose, hp.isHermitian.eq, Matrix.mul_sub, Matrix.mul_one,
    Matrix.sub_mul, h, sub_sub_cancel]
  exact Matrix.PosSemidef.one.smul ht.le

/-- A minimizer of the regularized cost supplies one common contraction X.
Both residual identities retain the full regularization term. -/
theorem smooth_of_min (ht : 0 < t) (Z U : ι → Matrix d d ℂ)
    (hmin : ∀ V, cost t Z U ≤ cost t Z V) :
    ∃ A B X, Smooth Z t A B X ∧ A.trace.re + B.trace.re ≤ cost t Z 0 := by
  let V := Z - U
  let A := rroot t U
  let B := croot t V
  have ha : A.PosDef := quad_root_pos ht (quad_row_psd U)
  have hb : B.PosDef := quad_root_pos ht (quad_col_psd V)
  let X : ι → Matrix d d ℂ := fun i => A⁻¹ * U i
  have hgrad : ∀ i, X i = V i * B⁻¹ :=
    quad_stationary A⁻¹ B⁻¹ ha.inv.isHermitian.eq hb.inv.isHermitian.eq Z U
      (quad_weight_min ht Z U hmin)
  have hu (i : ι) : U i = A * X i :=
    (A.mul_nonsing_inv_cancel_left (U i) (A.isUnit_iff_isUnit_det.mp ha.isUnit)).symm
  have hv (i : ι) : V i = X i * B := by
    rw [hgrad i, B.nonsing_inv_mul_cancel_right (V i) (B.isUnit_iff_isUnit_det.mp hb.isUnit)]
  have hr : A * row X * A = A * A - t • (1 : Matrix d d ℂ) := by
    have haa : A * A = row U + t • (1 : Matrix d d ℂ) :=
      CFC.sqrt_mul_sqrt_self _ (quad_regular_pos ht (quad_row_psd U)).posSemidef.nonneg
    rw [← quad_row_identity A ha.isHermitian.eq U X hu, haa, add_sub_cancel_right]
  have hc : B * col X * B = B * B - t • (1 : Matrix d d ℂ) := by
    have hbb : B * B = col V + t • (1 : Matrix d d ℂ) :=
      CFC.sqrt_mul_sqrt_self _ (quad_regular_pos ht (quad_col_psd V)).posSemidef.nonneg
    rw [← quad_col_identity B hb.isHermitian.eq V X hv, hbb, add_sub_cancel_right]
  refine ⟨A, B, X, ⟨ha.posSemidef.nonneg, hb.posSemidef.nonneg, quad_contract ht ha hr,
    quad_contract ht hb hc, ?_, hr, hc⟩, hmin 0⟩
  intro i
  rw [← hu i, ← hv i]
  change Z i = U i + (Z i - U i)
  rw [add_comm, sub_add_cancel]

end Pisier.Transfer
