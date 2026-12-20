import Transfer.Moments

/-! The saturated factorization gives a competitor for the row-column infimum. -/

noncomputable section
namespace Pisier.Transfer
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {ι d : Type} [Fintype ι] [Fintype d] [DecidableEq d]

private theorem split_cost_nonneg (q : ℝ) (U W : ι → Matrix d d ℂ) :
    0 ≤ rowNorm q U + colNorm q W := by
  have hr : 0 ≤ row U :=
    Finset.sum_nonneg fun i _ => (posSemidef_self_mul_conjTranspose (U i)).nonneg
  have hc : 0 ≤ col W :=
    Finset.sum_nonneg fun i _ => (posSemidef_conjTranspose_mul_self (W i)).nonneg
  exact add_nonneg (Real.rpow_nonneg (power_nonneg (q / 2) _ hr) (1 / q))
    (Real.rpow_nonneg (power_nonneg (q / 2) _ hc) (1 / q))

/-- Saturation identifies the two Gram sums of the explicit decomposition
with the squares of A and B. No attainment of the infimum is required. -/
theorem factor_Kq {Z X : ι → Matrix d d ℂ} {A B : Matrix d d ℂ}
    (f : Factor Z A B X) (q : ℝ) :
    Kq q Z ≤ (moment q A) ^ (1 / q) + (moment q B) ^ (1 / q) := by
  let V : ι → Matrix d d ℂ := fun i => A * X i
  have hA : Aᴴ = A := f.left.posSemidef.1.eq
  have hB : Bᴴ = B := f.right.posSemidef.1.eq
  have hW : Z - V = fun i => X i * B := by
    funext i
    change Z i - A * X i = X i * B
    rw [f.eqn i, add_sub_cancel_left]
  have hr : row V = A * A := by
    calc
      _ = A * (row X * A) := by
        simp only [row, V, conjTranspose_mul, hA, Matrix.sum_mul, Matrix.mul_sum,
          Matrix.mul_assoc]
      _ = _ := by rw [f.rsat]
  have hc : col (Z - V) = B * B := by
    calc
      _ = B * (col X * B) := by
        rw [hW]
        simp only [col, conjTranspose_mul, hB, Matrix.sum_mul, Matrix.mul_sum,
          Matrix.mul_assoc]
      _ = _ := by rw [f.csat]
  refine le_trans (b := rowNorm q V + colNorm q (Z - V)) ?_ ?_
  · unfold Kq
    refine ciInf_le ?_ V
    refine ⟨0, ?_⟩
    rintro _ ⟨U, rfl⟩
    exact split_cost_nonneg q U (Z - U)
  · apply le_of_eq
    rw [rowNorm, colNorm, hr, hc, moment, moment, hA, hB]

end Pisier.Transfer
