import Frame.Result
import Frame.Size

/-! A conditional form of the finite array proposition with the stated number of rows. -/

namespace Pisier

/-- For fixed r and k the single remaining existence input is the scalar one.
The statement quantifies over a matrix of size N_{t+1} by N_t at each of r+1
layers. It imposes no matrix-valued condition on these scalar systems. -/
def ScalarInput (k r : ℕ) (D : ℝ) : Prop :=
  ∃ C : ℕ, 0 < C ∧ (C : ℝ) ≤ D * Real.log (2 * (k : ℝ)) ∧
    ScalarSystems k r (rowSize k r) C

/-- The full sample count and trace estimate, conditional on the scalar input.
The constant is positive and depends only on r. -/
theorem array_of_scalar {k r : ℕ} {D : ℝ} (hk : 0 < k) (hr : 0 < r)
    (h : ScalarInput k r D) :
    0 < frameConstant r ∧
      ∃ M : ℕ, 0 < M ∧ (M : ℝ) ≤
        64 * ((r : ℝ) + 1) * (k : ℝ) ^ (1 + 3 / (r : ℝ)) *
          (D * Real.log (2 * (k : ℝ))) ^ (r + 1) ∧
        ∃ F : Matrix (Fin M) (Fin k) ℂ, FlatFrame F (frameConstant r) := by
  obtain ⟨C, hC, hc, hs⟩ := h
  obtain ⟨hb, _, hkb, hb'⟩ := rowSize_spec hk hr
  refine ⟨frameConstant_pos r, sampleCount k r (rowSize k r) C, ?_,
    sampleCount_le hk hb' hc, frame_from_scalar hk hr hb hC hkb hs⟩
  unfold sampleCount
  positivity

end Pisier
