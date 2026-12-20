import Transfer.Basic

/-! The two matrix-valued Parseval identities for a normalized scalar frame. -/

noncomputable section
namespace Pisier.Transfer
open scoped Matrix

variable {ι ω d : Type}

private def sliceRows (X : ι → Matrix d d ℂ) (p : d) : Matrix ι d ℂ :=
  Matrix.of fun i j => X i p j

variable [Fintype ι]

private theorem slice_act (F : Matrix ω ι ℂ) (X : ι → Matrix d d ℂ) (p : d) :
    sliceRows (act F X) p = F * sliceRows X p := by
  ext s j
  simp only [sliceRows, Matrix.of_apply, act, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply]

variable [Fintype d]

private theorem slice_gram (X : ι → Matrix d d ℂ) :
    (∑ i, (X i)ᴴ * X i) = ∑ p, (sliceRows X p)ᴴ * sliceRows X p := by
  ext j k
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, sliceRows,
    Matrix.of_apply]
  exact Finset.sum_comm

variable [Fintype ω] [DecidableEq ι] {F : Matrix ω ι ℂ}

private theorem act_column_gram (hF : Fᴴ * F = (Fintype.card ω : ℝ) • (1 : Matrix ι ι ℂ))
    (X : ι → Matrix d d ℂ) :
    (∑ s, (act F X s)ᴴ * act F X s) =
      (Fintype.card ω : ℝ) • (∑ i, (X i)ᴴ * X i) := by
  have h (V : Matrix ι d ℂ) : (F * V)ᴴ * (F * V) =
      (Fintype.card ω : ℝ) • (Vᴴ * V) := by
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Vᴴ Fᴴ F, hF,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [slice_gram (act F X), slice_gram X, Finset.smul_sum]
  simp only [slice_act, h]

/-- Both Gram sums are preserved after dividing by the number of frame rows. -/
theorem act_gram (hF : Fᴴ * F = (Fintype.card ω : ℝ) • (1 : Matrix ι ι ℂ))
    (X : ι → Matrix d d ℂ) :
    (∑ s, act F X s * (act F X s)ᴴ) = (Fintype.card ω : ℝ) • row X ∧
    (∑ s, (act F X s)ᴴ * act F X s) = (Fintype.card ω : ℝ) • col X := by
  refine ⟨?_, act_column_gram hF X⟩
  have ht (s : ω) : act F (fun i => (X i)ᵀ) s = (act F X s)ᵀ := by
    simp only [act, Matrix.transpose_sum, Matrix.transpose_smul]
  have hr := congrArg Matrix.transpose (act_column_gram hF (fun i => (X i)ᵀ))
  simpa only [row, ht, Matrix.transpose_smul, Matrix.transpose_sum, Matrix.transpose_mul,
    Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, Matrix.transpose_transpose] using hr

end Pisier.Transfer
