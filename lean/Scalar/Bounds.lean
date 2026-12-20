import Scalar.Frequency
import Scalar.Parseval
import Scalar.Convolution

/-! Pass from a single successful family of masks to the scalar hypotheses. -/

namespace Pisier.Scalar
open Matrix
open scoped Matrix

/-- The matrices used by both tests have the same support. In particular
the mixing bound applies to the squared moduli of the signed convolution. -/
theorem scalar_bounds {N b C : ℕ} [NeZero N] {ε : ℝ}
    (hb : 0 < b) (hc : 0 < C) (x : Fin C → Row N b) (hx : success x ε) :
    ∃ U : Matrix (Fin C × ZMod N) (ZMod N) ℂ, ScalarBounds U b ε := by
  obtain ⟨hd, hs, hu⟩ := hx
  obtain ⟨U, hsize, hflat, hm, ha⟩ := convolution_matrix hb hc x hd
  refine ⟨U, hsize, hflat, hm, ?_, ?_⟩
  · intro f hf
    have h := convolution_bounds hc x (coeff x false) f 0 ((1 + ε) / (b : ℝ)) (by
      intro u h
      constructor
      · exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
      · rw [unsigned_mean]
        exact div_le_div_of_nonneg_right (hu u (h.resolve_right (not_not.mpr hf))) (Nat.cast_nonneg _))
    have e (p) := ha false f p
    simp only [Bool.false_eq_true, if_false] at e
    simp only [e]
    exact h.2
  · intro f
    have h := convolution_bounds hc x (coeff x true) f (1 / 2) 2 (by
      intro u _
      simp only [signed_multiplier]
      exact hs u)
    have e (p) := ha true f p
    simp only [if_true] at e
    simp only [e]
    constructor
    · simpa only [avg, one_div, inv_mul_eq_div] using h.1
    · exact h.2

end Pisier.Scalar
