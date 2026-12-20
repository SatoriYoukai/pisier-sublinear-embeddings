import Scalar.Trials
import Scalar.Walk
import Scalar.Tilt
import Scalar.Choice
import Scalar.Collision

/-! The same positive rate works for every cyclic group and every sample width. -/

namespace Pisier.Scalar
open scoped Classical

/-- For each frequency there are two deviations and two types of multiplier.
A single choice of distinct rows controls all these tests at once. -/
theorem samples_exist {ε : ℝ} (he : 0 < ε) :
    ∃ l : ℝ, 0 < l ∧ ∀ {N b C : ℕ} [NeZero N], 0 < b → 0 < C →
      Real.exp (-(l / 2)) ≤ 1 - (b : ℝ) ^ 2 / (N : ℝ) →
      4 * (N : ℝ) < Real.exp (l * C / 2) →
      ∃ x : Fin C → Row N b, success x ε := by
  let δ := min ε (1/2)
  have hd : 0 < δ := lt_min he (by norm_num)
  obtain ⟨t, l, ht, hl, htilt⟩ := tilt_exists hd (min_le_right _ _)
  refine ⟨l, hl, ?_⟩
  intro N b C _ hb hc hg hcount
  have hsize : (Fintype.card (TestIndex N) : ℝ) < Real.exp (l * C / 2) := by
    simpa only [TestIndex, Fintype.card_prod, Fintype.card_bool, ZMod.card, Nat.cast_mul,
      Nat.cast_ofNat, ← mul_assoc, show (2:ℝ) * 2 = 4 by norm_num] using hcount
  have hdev (j : TestIndex N) :
      avg (fun x : Row N b => Real.exp (deviation t δ j x)) ≤ Real.exp (-l) := by
    let Y := probe j.2.1 j.2.2
    obtain ⟨hmean, hexp⟩ := walk hb Y (probe_unit _ _) (probe_centered _ _)
    have hs : |side j.1| = 1 := by unfold side; split <;> simp
    refine htilt (score b Y) ?_ hmean hexp _ hs
    intro x
    exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨x, hx, hz⟩ := choose_rows (C := C) (distinct (N := N) (b := b))
    (deviation t δ) l (hg.trans distinct_avg) hdev hsize
  exact ⟨x, successful x ht hc (min_le_right _ _) (min_le_left _ _) hx hz⟩

end Pisier.Scalar
