import Scalar.Existence
import Frame.Equation

/-! The unconditional rectangular estimate for fixed r ≥ 3 and all large k. -/

namespace Pisier
open scoped Matrix

/-- No scalar system is assumed. For each r ≥ 3 the constants D, K and the
positive lower bound depend only on r. For every k ≥ K, one matrix works
simultaneously in all positive rectangular dimensions. -/
theorem equationR_eventually {r : ℕ} (hr : 3 ≤ r) :
    0 < frameConstant r ∧
      ∃ D : ℝ, 0 < D ∧ ∃ K : ℕ, 0 < K ∧ ∀ k : ℕ, K ≤ k →
        ∃ M : ℕ, 0 < M ∧ (M : ℝ) ≤
          64 * ((r : ℝ) + 1) * (k : ℝ) ^ (1 + 3 / (r : ℝ)) *
            (D * Real.log (2 * (k : ℝ))) ^ (r + 1) ∧
          ∃ F : Matrix (Fin M) (Fin k) ℂ, Fᴴ * F = (M : ℝ) • (1 : Matrix (Fin k) (Fin k) ℂ) ∧
            EquationR F (frameConstant r) := by
  obtain ⟨D, hD, K, hK, h⟩ := scalarInput_eventually hr
  refine ⟨frameConstant_pos r, D, hD, K, hK, ?_⟩
  intro k hk
  exact (equationR_of_scalar (hK.trans_le hk) (by omega : 0 < r) (h k hk)).2

end Pisier
