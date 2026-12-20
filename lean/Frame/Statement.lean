import Frame.Basic

/-! The rectangular trace condition uses one fixed scalar matrix and all matrix sizes. -/

noncomputable section
namespace Pisier
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

/-- Normalized scalar frame with a uniform lower trace estimate for flat tuples. -/
def FlatFrame {ω ι : Type} [Fintype ω] [Fintype ι] [DecidableEq ι]
    (F : Matrix ω ι ℂ) (c : ℝ) : Prop :=
  Fᴴ * F = (Fintype.card ω : ℝ) • (1 : Matrix ι ι ℂ) ∧
    ∀ (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
      [Nonempty m] [Nonempty n] (Y : ι → Matrix m n ℂ),
      (∑ i, Y i * (Y i)ᴴ) = 1 → (∑ i, (Y i)ᴴ * Y i) ≤ 1 →
        c * (Fintype.card m : ℝ) ≤ (∑ p, nuclear (act F Y p)) / (Fintype.card ω : ℝ)

/-- Written at b = 1 to make independence of b and the input dimension explicit. -/
def frameConstant (r : ℕ) : ℝ :=
  parSigma r ^ 4 / (Real.sqrt ((r : ℝ) + 1) * layerConstant r 1)

theorem frameConstant_pos (r : ℕ) : 0 < frameConstant r :=
  div_pos (pow_pos (parSigma_pos r) _) (mul_pos (Real.sqrt_pos.mpr (by positivity))
    (layerConstant_pos r 1))

theorem frameConstant_eq (r b : ℕ) (hb : 0 < b) :
    frameConstant r = parSigma r ^ 4 / (Real.sqrt ((r : ℝ) + 1) * layerConstant r b) := by
  have h : parL r 1 ^ 2 / (1 : ℝ) = parL r b ^ 2 / (b : ℝ) := by
    simpa using (parL_sq_div r 1 (by decide)).trans (parL_sq_div r b hb).symm
  have f (x : ℕ) : fourthBound x (parEps r) (parGamma r) (parL r x) =
      2 * (parGamma r ^ 2 + (1 + parEps r) * (parL r x ^ 2 / (x : ℝ)) * parGamma r) := by
    unfold fourthBound
    ring
  unfold frameConstant layerConstant
  rw [f, f b, Nat.cast_one, h]

end Pisier
