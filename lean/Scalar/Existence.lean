import Scalar.Sampling
import Scalar.Constants
import Scalar.Numbering
import Scalar.Bounds
import Frame.Array

/-! A common width multiplier for all required group orders. -/

namespace Pisier
open Scalar

/-- For each fixed r ≥ 3 the two constants precede the width k. The same C
can be used for every depth t, although the masks can be chosen separately. -/
theorem scalarInput_eventually {r : ℕ} (hr : 3 ≤ r) :
    ∃ D : ℝ, 0 < D ∧ ∃ K : ℕ, 0 < K ∧ ∀ k : ℕ, K ≤ k → ScalarInput k r D := by
  obtain ⟨l, hl, hs⟩ := samples_exist (parEps_pos r)
  obtain ⟨D, hD, K, hK, hp⟩ := constants hr hl
  refine ⟨D, hD, K, hK, ?_⟩
  intro k hk
  have hk0 := hK.trans_le hk
  have hb := (rowSize_spec hk0 (by omega : 0 < r)).1
  obtain ⟨C, hc, hc', hcounts⟩ := hp k hk
  refine ⟨C, hc, hc', ?_⟩
  intro t ht
  let N := k * C ^ t
  let : NeZero N := ⟨(Nat.mul_pos hk0 (pow_pos hc t)).ne'⟩
  obtain ⟨hg, hn⟩ := hcounts t ht
  obtain ⟨x, hx⟩ := hs (N := N) hb hc hg hn
  obtain ⟨U, hu⟩ := scalar_bounds hb hc x hx
  have hsize : Fintype.card (Fin C × ZMod N) = k * C ^ (t + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, pow_succ]
    dsimp only [N]
    ring
  exact number_matrix hu hsize (ZMod.card N)

end Pisier
