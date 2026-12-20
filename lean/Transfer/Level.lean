import Transfer.Basic

/-! A pointwise counting estimate. Two scalar Young inequalities cover all levels. -/

namespace Pisier.Transfer
open Scalar

theorem level_point {c L u l h r H W M G N : ℝ}
    (hc : 0 < c) (hu : 0 < u) (hh : 0 ≤ h) (hn : 0 ≤ N) (hH : 0 ≤ H)
    (hr : r ≤ W + Real.sqrt (h * H)) (hw : u * W ≤ M)
    (hm : M ≤ (c / 4 * u) * l + Real.sqrt (N * G))
    (hg : G ≤ 4 * (L * u)^2 * H) :
    c * r ≤ c^2 / 4 * l + h + c^2 / 2 * H + 4 * L^2 * N := by
  have hsmall : c * Real.sqrt (h * H) ≤ h + c^2 / 4 * H := by
    conv_lhs => lhs; rw [← Real.sqrt_sq hc.le]
    rw [← Real.sqrt_mul (sq_nonneg c)]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,
      by nlinarith only [sq_nonneg (h - c^2 / 4 * H)]⟩
  have hbig : c * Real.sqrt (N * G) ≤ u * (4 * L^2 * N + c^2 / 4 * H) := by
    conv_lhs => lhs; rw [← Real.sqrt_sq hc.le]
    rw [← Real.sqrt_mul (sq_nonneg c)]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hs := mul_le_mul_of_nonneg_left hg (mul_nonneg (sq_nonneg c) hn)
    have hp := sq_nonneg (u * (4 * L^2 * N - c^2 / 4 * H))
    linarith only [hs, hp]
  apply le_of_mul_le_mul_left _ hu
  have h₁ := mul_le_mul_of_nonneg_left hr (mul_pos hu hc).le
  have h₂ := mul_le_mul_of_nonneg_left (hw.trans hm) hc.le
  have h₃ := mul_le_mul_of_nonneg_left hsmall hu.le
  linarith only [h₁, h₂, h₃, hbig]

theorem level_average {ω : Type} [Fintype ω] [Nonempty ω]
    {c L l h : ℝ} (hc : 0 < c) (r H N : ω → ℝ)
    (hr : c * l ≤ avg r) (hh : avg H = l)
    (hpt : ∀ s, c * r s ≤ c^2 / 4 * l + h + c^2 / 2 * H s + 4 * L^2 * N s) :
    l ≤ 4 / c^2 * h + (16 * L^2 / c^2) * avg N := by
  have hw : 0 < (Fintype.card ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : c * avg r ≤ c^2 / 4 * l + h + c^2 / 2 * avg H + 4 * L^2 * avg N := by
    have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at s
    unfold avg
    field_simp
    linarith only [s]
  rw [hh] at hsum
  have hs := mul_le_mul_of_nonneg_left hr hc.le
  field_simp
  linarith only [hs, hsum]

end Pisier.Transfer
