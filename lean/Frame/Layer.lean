import Frame.Support

/-! From scalar estimates with uniform probabilities to a regular incidence layer. -/

namespace Pisier

private theorem support_total {x y b w n : ℝ} (hb : 0 < b) (hw : 0 < w)
    (h : b⁻¹ * x / w = y / n) : x = w * b / n * y := by
  rw [div_eq_iff hw.ne', inv_mul_eq_div, div_eq_iff hb.ne'] at h
  rw [h]
  ring

private theorem support_mixing {x y b w n ε : ℝ} (hb : 0 < b) (hw : 0 < w)
    (h : (b ^ 2)⁻¹ * x / w ≤ (1 + ε) / b * (y / n)) :
    x ≤ w * b / n * (1 + ε) * y := by
  rw [div_le_iff₀ hw, inv_mul_eq_div, div_le_iff₀ (pow_pos hb 2)] at h
  refine h.trans_eq ?_
  calc
    _ = ((1 + ε) / b * b) * (y / n) * w * b := by ring
    _ = _ := by rw [div_mul_cancel₀ _ hb.ne']; ring

variable {ι ω : Type} [Fintype ι] [Fintype ω] [Nonempty ι] [Nonempty ω] [DecidableEq ι]
    {b : ℕ} {ε : ℝ} {U : Matrix ω ι ℂ}

/-- A flat scalar matrix determines the supports, their enumeration and the phases.
Passing from the two uniform probability measures to counting measure gives
column degree (card ω) b / (card ι). -/
noncomputable def ScalarBounds.toLayer (s : ScalarBounds U b ε) (hb : 0 < b) (he : 0 ≤ ε) :
    Layer ι ω b ε where
  S := supportRow U
  enumerate := fun t => (Finset.equivFinOfCardEq (s.size t)).symm
  d := (Fintype.card ω : ℝ) * (b : ℝ) / (Fintype.card ι : ℝ)
  inc := by
    have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
    have hw : (0 : ℝ) < Fintype.card ω := Nat.cast_pos.mpr Fintype.card_pos
    refine ⟨hb', div_nonneg (mul_nonneg hw.le hb'.le) (Nat.cast_nonneg _), he, ?_, ?_, ?_⟩
    · intro t
      rw [s.size t]
    · intro f
      have h := s.mean f
      simp only [s.mean_eq hb f, ← Finset.mul_sum] at h
      exact support_total hb' hw h
    · intro f hf
      have h := s.mixing f hf
      simp only [s.mix_eq hb f, ← Finset.mul_sum] at h
      exact support_mixing hb' hw h
  z := rowPhase U b
  phase_norm := s.phase hb
  bound := by
    constructor
    intro f
    simp only [s.signed_eq hb f]
    exact s.signed f

end Pisier
