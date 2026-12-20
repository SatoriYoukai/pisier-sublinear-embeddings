import Transfer.Sylvester
import Transfer.Count
import Transfer.Bands
import Transfer.Level

/-! Local singular-value counts from a spectral band and the opposite high tail. -/

namespace Pisier.Transfer
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]

private theorem split_tail (T : Matrix d d ℂ) {Q : Matrix d d ℂ} (hq : Qᴴ = Q) (hi : Q * Q = Q) :
    nuclear T ≤ nuclear (T * Q) + Real.sqrt ((1 - Q).trace.re * hs T) := by
  have he : (1 - Q)ᴴ = 1 - Q := by rw [conjTranspose_sub, conjTranspose_one, hq]
  have hej : (1 - Q) * (1 - Q) = 1 - Q := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hi, sub_self, sub_zero]
  have hh : 0 ≤ (1 - Q).trace.re := (count_hs_projection he hej) ▸ hs_nonneg (1 - Q)
  have ht : T * Q + T * (1 - Q) = T := by
    rw [← Matrix.mul_add, add_comm Q, sub_add_cancel, Matrix.mul_one]
  have hn := nuclear_add (T * Q) (T * (1 - Q))
  rw [ht] at hn
  refine hn.trans (add_le_add le_rfl ((nuclear_project he hej ?_).trans ?_))
  · rw [Matrix.mul_assoc, hej]
  · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (count_contract T (1 - Q) he hej) hh)

theorem compression [Nonempty d] {A B P Q D T : Matrix d d ℂ} {u c L : ℝ}
    (hc : 0 < c) (hu : 0 < u) (huv : u ≤ L * u)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hp : Band A P u (L * u)) (hq : Band B Q 0 (L * u))
    (ht : P * T = T) (hd : P * D * Q = A * (T * Q) + T * Q * B) :
    c * nuclear T ≤ c^2 / 4 * P.trace.re + (1 - Q).trace.re + c^2 / 2 * hs T +
      4 * L^2 * count D (c / 4 * u) := by
  have he : P * (T * Q) = T * Q := by rw [← Matrix.mul_assoc, ht]
  have hf : T * Q * Q = T * Q := by rw [Matrix.mul_assoc, hq.idem]
  have hs := nuclear_sylvester hb hp.low he
  have hg := band_hs hp hq hu huv he hf ha hb
  rw [← hd] at hs hg
  have hh : 0 ≤ (1 - Q).trace.re := by
    have h₁ : (1 - Q)ᴴ = 1 - Q := by rw [conjTranspose_sub, conjTranspose_one, hq.adj]
    have h₂ : (1 - Q) * (1 - Q) = 1 - Q := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hq.idem, sub_self, sub_zero]
    rw [← count_hs_projection h₁ h₂]
    exact hs_nonneg _
  have hn : 0 ≤ count D (c / 4 * u) := by
    unfold count above
    exact Finset.sum_nonneg fun _ _ => by split <;> simp
  exact level_point hc hu hh hn (hs_nonneg T) (split_tail T hq.adj hq.idem) hs
    (nuclear_compress hp.adj hp.idem hq.adj hq.idem D (by positivity))
    (hg.trans (mul_le_mul_of_nonneg_left (count_contract T Q hq.adj hq.idem) (by positivity)))

end Pisier.Transfer
