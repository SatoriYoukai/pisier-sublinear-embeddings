import Pisier.Characters
import Pisier.Incidence

/-! The local test uses any enumeration of each neighborhood. -/

noncomputable section
namespace Pisier

def test {ι ω m n : Type} {b : ℕ} [NeZero (8 * b ^ 3)] (S : ω → Finset ι)
    (e : ∀ t, Fin b ≃ ↥(S t)) (Y : ι → Matrix m n ℂ)
    (p : ω × ZMod (8 * b ^ 3)) : Matrix m n ℂ :=
  (Real.sqrt (b : ℝ))⁻¹ • ∑ i : Fin b, phase p.2 i • Y (e p.1 i)

end Pisier
