import Scalar.Equation

/-! Ordinary finite trace moments and the row-column decomposition functional. -/

noncomputable section
namespace Pisier.Transfer
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {ι d : Type} [Fintype ι] [Fintype d] [DecidableEq d]

def row (Z : ι → Matrix d d ℂ) : Matrix d d ℂ := ∑ i, Z i * (Z i)ᴴ
def col (Z : ι → Matrix d d ℂ) : Matrix d d ℂ := ∑ i, (Z i)ᴴ * Z i

def power (q : ℝ) (A : Matrix d d ℂ) : ℝ :=
  (cfc (fun t : ℝ => t ^ q) A).trace.re

def moment (q : ℝ) (D : Matrix d d ℂ) : ℝ := power (q / 2) (D * Dᴴ)

def rowNorm (q : ℝ) (X : ι → Matrix d d ℂ) : ℝ := (power (q / 2) (row X)) ^ (1 / q)
def colNorm (q : ℝ) (X : ι → Matrix d d ℂ) : ℝ := (power (q / 2) (col X)) ^ (1 / q)

def Kq (q : ℝ) (X : ι → Matrix d d ℂ) : ℝ :=
  ⨅ V : ι → Matrix d d ℂ, rowNorm q V + colNorm q (X - V)

def singular (D : Matrix d d ℂ) (j : d) : ℝ :=
  Real.sqrt ((isHermitian_mul_conjTranspose_self D).eigenvalues j)

def above {α : Type} [Fintype α] (f : α → ℝ) (u : ℝ) : ℝ :=
  ∑ i, if u < f i then (1 : ℝ) else 0

def count (D : Matrix d d ℂ) (u : ℝ) : ℝ := above (singular D) u

structure Factor (Z : ι → Matrix d d ℂ) (A B : Matrix d d ℂ) (X : ι → Matrix d d ℂ) : Prop where
  left : 0 ≤ A
  right : 0 ≤ B
  rle : row X ≤ 1
  cle : col X ≤ 1
  eqn : ∀ i, Z i = A * X i + X i * B
  rsat : row X * A = A
  csat : col X * B = B

structure Band (A P : Matrix d d ℂ) (u v : ℝ) : Prop where
  adj : Pᴴ = P
  idem : P * P = P
  comm : A * P = P * A
  low : u • P ≤ A * P
  high : A * P ≤ v • P

end Pisier.Transfer
