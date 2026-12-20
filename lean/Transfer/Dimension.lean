import Transfer.PowerSize
import Transfer.Padding

/-! One Parseval frame satisfying (R) at the exact width for every positive n. -/

noncomputable section
namespace Pisier.Transfer
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

private theorem weaken_equationR {ω ι : Type} [Fintype ω] [Fintype ι]
    {F : Matrix ω ι ℂ} {c C : ℝ} (h : EquationR F C) (hc : c ≤ C) :
    EquationR F c := by
  intro d e _ _ _ _ _ _ X hX hY
  exact (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (Fintype.card d))).trans
    (h d e X hX hY)

/-- Uniformity in n comes from fixing r and the sampling threshold N first.
For n below N, pad the coordinate frame of width k ≤ n instead. -/
theorem dimension {α : ℝ} (ha : 0 < α) (hb : α < 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ n : ℕ, 0 < n →
      let k := ⌊(n : ℝ) ^ α⌋₊
      ∃ F : Matrix (Fin n) (Fin k) ℂ,
        Fᴴ * F = (n : ℝ) • (1 : Matrix (Fin k) (Fin k) ℂ) ∧ EquationR F c := by
  obtain ⟨r, hr, hsize⟩ := power_size ha hb
  obtain ⟨hframe, D, hD, K, _, harray⟩ := equationR_eventually hr
  obtain ⟨N, hN, hfit⟩ := hsize D K hD
  let c := min 1 (min (frameConstant r / 2) (1 / Real.sqrt (N : ℝ) / 2))
  have hc : 0 < c := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hboth : c ≤ min (frameConstant r / 2) (1 / Real.sqrt (N : ℝ) / 2) :=
    min_le_right _ _
  refine ⟨c, hc, min_le_left _ _, ?_⟩
  intro n hn
  let k := ⌊(n : ℝ) ^ α⌋₊
  by_cases hlarge : N ≤ n
  · obtain ⟨hK, hbound⟩ := hfit n hlarge
    obtain ⟨M, hM, hcount, F, hF, hR⟩ := harray k hK
    have hMn : M ≤ n := Nat.cast_le.mp (hcount.trans hbound)
    obtain ⟨G, hG, hRG⟩ := pad hframe hM hMn F hF hR
    exact ⟨G, hG, weaken_equationR hRG (hboth.trans (min_le_left _ _))⟩
  · obtain ⟨hk, hkn⟩ := floor_width ha hb hn
    have hkN : (k : ℝ) ≤ N := Nat.cast_le.mpr (hkn.trans (le_of_not_ge hlarge))
    have hk0 : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
    have hsmall : c ≤ 1 / Real.sqrt (k : ℝ) / 2 := by
      refine (hboth.trans (min_le_right _ _)).trans ?_
      exact div_le_div_of_nonneg_right
        (one_div_le_one_div_of_le hk0 (Real.sqrt_le_sqrt hkN)) (by norm_num)
    obtain ⟨F, hF, hR⟩ := coordinate hk
    obtain ⟨G, hG, hRG⟩ := pad (one_div_pos.mpr hk0) hk hkn F hF hR
    exact ⟨G, hG, weaken_equationR hRG hsmall⟩

end Pisier.Transfer
