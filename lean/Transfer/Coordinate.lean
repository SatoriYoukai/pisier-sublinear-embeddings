import Transfer.Basic

/-! A single square coordinate frame for widths below the sampling threshold. -/

noncomputable section
namespace Pisier.Transfer
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {k : ℕ} {d e : Type} [Fintype d] [Fintype e] [DecidableEq d]

-- All the eigenvalues of the row Gram are in [0,1], so their square
-- roots dominate them term by term, even when the matrix has a kernel.
private theorem coordinate_contraction (Y : Matrix d e ℂ) (hy : Y * Yᴴ ≤ 1) :
    hs Y ≤ nuclear Y := by
  have h := isHermitian_mul_conjTranspose_self Y
  have hu := (CFC.le_one_iff (R := ℝ) (Y * Yᴴ) h).mp hy
  rw [h.spectrum_real_eq_range_eigenvalues] at hu
  rw [hs, h.trace_eq_sum_eigenvalues, Complex.re_sum]
  simp only [nuclear]
  exact Finset.sum_le_sum fun i _ => Real.le_sqrt_self_iff.mpr (hu _ ⟨i, rfl⟩)

-- Sum over the tuple index before taking the row dimension as a trace.
private theorem coordinate_sum (X : Fin k → Matrix d e ℂ)
    (hX : (∑ i, X i * (X i)ᴴ) = 1) :
    (Fintype.card d : ℝ) ≤ ∑ i, nuclear (X i) := by
  have ht : (∑ i, hs (X i)) = (Fintype.card d : ℝ) := by
    simpa only [trace_sum, Complex.re_sum, trace_one, Complex.natCast_re, hs] using
      congrArg (fun A : Matrix d d ℂ => A.trace.re) hX
  rw [← ht]
  refine Finset.sum_le_sum fun i _ => coordinate_contraction _ ?_
  exact (Finset.single_le_sum (f := fun j => X j * (X j)ᴴ)
    (fun j _ => (posSemidef_self_mul_conjTranspose (X j)).nonneg)
    (Finset.mem_univ i)).trans_eq hX

omit [Fintype d] [Fintype e] [DecidableEq d] in
private theorem coordinate_act (X : Fin k → Matrix d e ℂ) (i : Fin k) :
    act (1 : Matrix (Fin k) (Fin k) ℂ) X i = X i := by
  unfold act
  rw [Finset.sum_eq_single i]
  · rw [Matrix.one_apply_eq, one_smul]
  · intro j _ hj
    rw [Matrix.one_apply_ne (Ne.symm hj), zero_smul]
  · simp

/-- The matrix √k I has Gram k I and satisfies (R) with constant 1/√k.
The lower estimate already follows from the left flatness assumption. -/
theorem coordinate (hk : 0 < k) :
    ∃ F : Matrix (Fin k) (Fin k) ℂ,
      Fᴴ * F = (k : ℝ) • (1 : Matrix (Fin k) (Fin k) ℂ) ∧
      EquationR F (1 / Real.sqrt (k : ℝ)) := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  let F := Real.sqrt (k : ℝ) • (1 : Matrix (Fin k) (Fin k) ℂ)
  have hF : Fᴴ * F = (k : ℝ) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
    unfold F
    rw [conjTranspose_smul, star_trivial, conjTranspose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul, Real.mul_self_sqrt hk'.le]
  refine ⟨F, hF, FlatFrame.equationR ?_⟩
  refine ⟨by simpa only [Fintype.card_fin] using hF, ?_⟩
  intro m n _ _ _ _ _ _ X hX _
  simp only [F, act_scale, coordinate_act, nuclear_real_smul _ (Real.sqrt_nonneg _),
    ← Finset.mul_sum, Fintype.card_fin]
  rw [le_div_iff₀ hk']
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (coordinate_sum X hX) (Real.sqrt_nonneg (k : ℝ)))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_eq_iff (Real.sqrt_pos.mpr hk').ne', mul_right_comm (Real.sqrt _) _ (Real.sqrt _),
    Real.mul_self_sqrt hk'.le, one_mul, mul_comm]

end Pisier.Transfer
