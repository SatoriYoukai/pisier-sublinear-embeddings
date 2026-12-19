import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rectangular Hilbert--Schmidt energy and ordered overlap of a family of Grams. -/

noncomputable section
namespace Pisier
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {ι m n : Type} [Fintype ι] [Fintype m] [Fintype n]

/-- The squared Hilbert--Schmidt norm, with ordinary trace. -/
def hs (X : Matrix m n ℂ) : ℝ := (X * Xᴴ).trace.re

theorem hs_eq_sum (X : Matrix m n ℂ) :
    hs X = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  simp only [hs, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem hs_nonneg (X : Matrix m n ℂ) : 0 ≤ hs X := by
  rw [hs_eq_sum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Off-diagonal sum over ordered pairs, with no factor of one half. -/
def cross [DecidableEq ι] (F : ι → Matrix m m ℂ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else ((F i * F j).trace).re

end Pisier
