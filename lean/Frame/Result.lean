import Frame.Assembly
import Frame.Reindex
import Frame.Layer

/-! The only existence assumption in this implication is a scalar matrix at each size. -/

noncomputable section
namespace Pisier
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

/-- A family of scalar systems with the paper's sizes. The existential
quantifiers do not involve a matrix amplification parameter. -/
def ScalarSystems (k r b C : ℕ) : Prop :=
  ∀ t : ℕ, t ≤ r → ∃ U : Matrix (Fin (k * C ^ (t + 1))) (Fin (k * C ^ t)) ℂ,
    ScalarBounds U b (parEps r)

/-- Given only the scalar systems, one fixed finite matrix has normalized columns
and the lower trace bound for all flat rectangular tuples. -/
theorem frame_from_scalar {k r b C : ℕ} (hk : 0 < k) (hr : 0 < r)
    (hb : 0 < b) (hC : 0 < C) (hkb : k ≤ b ^ r) (hs : ScalarSystems k r b C) :
    ∃ F : Matrix (Fin (sampleCount k r b C)) (Fin k) ℂ, FlatFrame F (frameConstant r) := by
  let I := fun t : ℕ => Fin (k * C ^ t)
  let : ∀ t, Nonempty (I t) := fun t => ⟨⟨0, Nat.mul_pos hk (pow_pos hC t)⟩⟩
  let : NeZero (8 * b ^ 3) := ⟨(by positivity : 0 < 8 * b ^ 3).ne'⟩
  have h0 : Fintype.card (I 0) = k := by simp [I]
  have hI : ∀ t, t ≤ r + 1 → Fintype.card (I t) = Fintype.card (I 0) * C ^ t := by
    intro t _
    rw [h0]
    exact Fintype.card_fin _
  choose U hU using hs
  let A : Layers I r b (parEps r) :=
    fun t ht => (hU t ht).toLayer hb (parEps_pos r).le
  obtain ⟨F, hF⟩ := assemble A hr hb (h0.le.trans hkb) hC hI
  have hM := samples_card b hC hI
  rw [h0] at hM
  exact hF.reindex hM h0

/-- This is the closed expression for the constant, independent of k, C and b. -/
theorem frameConstant_explicit (r : ℕ) :
    frameConstant r = parSigma r ^ 4 / (Real.sqrt ((r : ℝ) + 1) *
      Real.sqrt ((2 * (parGamma r ^ 2 + (1 + parEps r) *
        (2 * parGamma r / parSigma r ^ 2) ^ 2 * parGamma r)) * parGamma r)) := by
  simp only [frameConstant, layerConstant, fourthBound, parL, Nat.cast_one, Real.sqrt_one,
    mul_one, div_one]
  rw [mul_comm (parGamma r)]

end Pisier
