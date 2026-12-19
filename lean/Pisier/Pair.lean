import Pisier.Basic

/-! The two pairings in the fourth moment of a rectangular matrix sum. -/

noncomputable section
namespace Pisier
open scoped Matrix

variable {ι m n : Type}

-- Only the common diagonal needs a sign condition.
private theorem pair_entry [DecidableEq ι] (f : ι → ι → ι → ι → ℝ)
    (hf : ∀ i, 0 ≤ f i i i i) (i j k l : ι) :
    (if (i = j ∧ k = l) ∨ (i = l ∧ k = j) then f i j k l else 0) ≤
      (if k = l then (if i = j then f i j k l else 0) else 0) +
      (if i = l then (if k = j then f i j k l else 0) else 0) := by
  by_cases hij : i = j
  · subst j
    by_cases hkl : k = l
    · subst l
      by_cases hik : i = k
      · subst k
        simpa using hf i
      · simp [hik]
    · simp [hkl, ite_and]
  · simp [hij, ite_and]

variable [Fintype ι]

private theorem pair_sum [DecidableEq ι] (f : ι → ι → ι → ι → ℝ)
    (hf : ∀ i, 0 ≤ f i i i i) :
    (∑ i, ∑ j, ∑ k, ∑ l,
      if (i = j ∧ k = l) ∨ (i = l ∧ k = j) then f i j k l else 0) ≤
    (∑ i, ∑ k, f i i k k) + (∑ i, ∑ j, f i j j i) := by
  calc
    _ ≤ ∑ i, ∑ j, ∑ k, ∑ l,
        ((if k = l then (if i = j then f i j k l else 0) else 0) +
         (if i = l then (if k = j then f i j k l else 0) else 0)) := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => pair_entry f hf i j k l
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      refine congrArg₂ (fun a b : ℝ => a + b) ?_ ?_
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        simp only [Fintype.sum_ite_eq]
      · simp only [Fintype.sum_ite_eq, Fintype.sum_ite_eq']

variable [Fintype m] [Fintype n]

private theorem hs_hermitian_sum (T : ι → Matrix m m ℂ) (hT : ∀ i, (T i)ᴴ = T i) :
    hs (∑ i, T i) = ∑ i, ∑ j, ((T i * T j).trace).re := by
  rw [hs, Matrix.conjTranspose_sum, Matrix.sum_mul]
  simp only [hT, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]

/-- The union of the two pairing patterns counts the common diagonal once.
The row and column energies together count it twice. -/
theorem fourth_pairs [DecidableEq ι] (A : ι → Matrix m n ℂ) :
    (∑ i, ∑ j, ∑ k, ∑ l,
      if (i = j ∧ k = l) ∨ (i = l ∧ k = j) then
        ((A i * (A j)ᴴ * (A k * (A l)ᴴ)).trace).re else 0) ≤
    hs (∑ i, A i * (A i)ᴴ) + hs (∑ i, (A i)ᴴ * A i) := by
  let f := fun i j k l => ((A i * (A j)ᴴ * (A k * (A l)ᴴ)).trace).re
  have hf : ∀ i, 0 ≤ f i i i i := by
    intro i
    simpa only [f, hs, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      using hs_nonneg (A i * (A i)ᴴ)
  refine (pair_sum f hf).trans_eq ?_
  rw [hs_hermitian_sum (fun i => A i * (A i)ᴴ) (fun i => by simp),
      hs_hermitian_sum (fun i => (A i)ᴴ * A i) (fun i => by simp)]
  refine congrArg₂ (fun a b : ℝ => a + b) ?_ ?_
  · rfl
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only [f]
  rw [Matrix.trace_mul_cycle' (A i * (A j)ᴴ) (A j) (A i)ᴴ]
  simp only [Matrix.mul_assoc]

end Pisier
