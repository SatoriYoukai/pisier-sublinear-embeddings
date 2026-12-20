import Transfer.Basic

noncomputable section
namespace Pisier.Transfer
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {ι d : Type} [Fintype ι] [Fintype d] [DecidableEq d]

def rroot (t : ℝ) (U : ι → Matrix d d ℂ) : Matrix d d ℂ := CFC.sqrt (row U + t • (1 : Matrix d d ℂ))
def croot (t : ℝ) (V : ι → Matrix d d ℂ) : Matrix d d ℂ := CFC.sqrt (col V + t • (1 : Matrix d d ℂ))
def cost (t : ℝ) (Z U : ι → Matrix d d ℂ) : ℝ :=
  (rroot t U).trace.re + (croot t (Z - U)).trace.re
structure Smooth (Z : ι → Matrix d d ℂ) (t : ℝ) (A B : Matrix d d ℂ)
    (X : ι → Matrix d d ℂ) : Prop where
  left : 0 ≤ A
  right : 0 ≤ B
  rle : row X ≤ 1
  cle : col X ≤ 1
  eqn : ∀ i, Z i = A * X i + X i * B
  rsat : A * row X * A = A * A - t • (1 : Matrix d d ℂ)
  csat : B * col X * B = B * B - t • (1 : Matrix d d ℂ)

end Pisier.Transfer
