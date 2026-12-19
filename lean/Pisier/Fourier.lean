import Pisier.Basic

/-! Exact fourth moment of a rectangular matrix sum under scalar phase orthogonality. -/

namespace Pisier
open scoped Matrix

variable {ι τ m n : Type} [Fintype ι] [Fintype τ] [Fintype m] [Fintype n]

omit [Fintype m] in
private theorem phase_gram (A : ι → Matrix m n ℂ) (u : ι → ℂ) :
    (∑ i, u i • A i) * (∑ i, u i • A i)ᴴ =
      ∑ i, ∑ j, (u i * star (u j)) • (A i * (A j)ᴴ) := by
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
  simp only [Matrix.mul_sum, Matrix.conjTranspose_smul]
  simp only [Matrix.smul_mul]
  simp only [Matrix.mul_smul, smul_smul]

private theorem phase_fourth (A : ι → Matrix m n ℂ) (u : ι → ℂ) :
    hs ((∑ i, u i • A i) * (∑ i, u i • A i)ᴴ) =
      ∑ i, ∑ j, ∑ k, ∑ l, ((u i * star (u j) * (u k * star (u l))) *
        (A i * (A j)ᴴ * (A k * (A l)ᴴ)).trace).re := by
  rw [hs, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, phase_gram]
  simp only [Matrix.sum_mul]
  simp only [Matrix.mul_sum]
  simp only [Matrix.smul_mul]
  simp only [Matrix.mul_smul, smul_smul]
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Complex.re_sum]

private theorem phase_sum_comm (f : τ → ι → ι → ι → ι → ℝ) :
    (∑ t, ∑ i, ∑ j, ∑ k, ∑ l, f t i j k l) =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ t, f t i j k l := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The two possible pairings form a union, so their common diagonal is counted once. -/
theorem fourth_expansion [DecidableEq ι] (A : ι → Matrix m n ℂ) (z : τ → ι → ℂ)
    (hz : ∀ i j k l : ι, (∑ t, z t i * star (z t j) * (z t k * star (z t l))) =
      if (i = j ∧ k = l) ∨ (i = l ∧ k = j) then (Fintype.card τ : ℂ) else 0) :
    (∑ t, hs ((∑ i, z t i • A i) * (∑ i, z t i • A i)ᴴ)) =
      (Fintype.card τ : ℝ) * ∑ i, ∑ j, ∑ k, ∑ l,
        if (i = j ∧ k = l) ∨ (i = l ∧ k = j)
        then (A i * (A j)ᴴ * (A k * (A l)ᴴ)).trace.re else 0 := by
  simp only [phase_fourth]
  rw [phase_sum_comm]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [← Complex.re_sum, ← Finset.sum_mul, hz]
  by_cases h : (i = j ∧ k = l) ∨ (i = l ∧ k = j) <;> simp [h, Complex.mul_re]

end Pisier
