import Frame.Basic

/-! Scalar assumptions in uniform probability measure on both point sets. -/

noncomputable section
namespace Pisier
open Matrix

variable {ι ω : Type} [Fintype ι] [Fintype ω]

def supportRow (U : Matrix ω ι ℂ) (t : ω) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => U t i ≠ 0

def rowPhase (U : Matrix ω ι ℂ) (b : ℕ) (t : ω) (i : ↥(supportRow U t)) : ℂ :=
  Real.sqrt (b : ℝ) • U t i

def squaredModulus (U : Matrix ω ι ℂ) : Matrix ω ι ℂ :=
  Matrix.of fun t i => ((‖U t i‖ ^ 2 : ℝ) : ℂ)

/-- All inequalities here concern only scalar vectors. Squared moduli act
by the probability matrix P and the phases occur in U itself. -/
structure ScalarBounds (U : Matrix ω ι ℂ) (b : ℕ) (ε : ℝ) : Prop where
  size : ∀ t, (supportRow U t).card = b
  flat : ∀ t i, U t i ≠ 0 → ‖U t i‖ = (Real.sqrt (b : ℝ))⁻¹
  mean : ∀ f : ι → ℝ,
    (∑ t, ∑ i, ‖U t i‖ ^ 2 * f i) / (Fintype.card ω : ℝ) =
      (∑ i, f i) / (Fintype.card ι : ℝ)
  mixing : ∀ f : ι → ℂ, (∑ i, f i) = 0 →
    (∑ t, ‖(squaredModulus U *ᵥ f) t‖ ^ 2) / (Fintype.card ω : ℝ) ≤
      (1 + ε) / (b : ℝ) * ((∑ i, ‖f i‖ ^ 2) / (Fintype.card ι : ℝ))
  signed : ∀ f : ι → ℂ,
    (∑ i, ‖f i‖ ^ 2) / (Fintype.card ι : ℝ) / 2 ≤
      (∑ t, ‖(U *ᵥ f) t‖ ^ 2) / (Fintype.card ω : ℝ) ∧
    (∑ t, ‖(U *ᵥ f) t‖ ^ 2) / (Fintype.card ω : ℝ) ≤
      2 * ((∑ i, ‖f i‖ ^ 2) / (Fintype.card ι : ℝ))

end Pisier
