import Transfer.BandLift
import Transfer.BandHS

/-! The left band is (u,v] and the right band is [0,v]. -/

namespace Pisier.Transfer
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]

-- Factor the projection through A using the reciprocal on its positive spectrum.
private theorem band_support {A R : Matrix d d ℂ} (ha : 0 ≤ A) (hra : R * A = A)
    (p : d → ℝ) (hp : ∀ i, p i ≠ 0 → 0 < singular A i) :
    R * bandLift A p = bandLift A p := by
  let g : d → ℝ := fun i => (singular A i)⁻¹ * p i
  have he : A * bandLift A g = bandLift A p := by
    have h := bandLift_mul A (singular A) g
    rw [bandLift_singular ha] at h
    rw [h]
    apply congrArg (bandLift A)
    funext i
    by_cases hi : p i = 0
    · simp [g, hi]
    · exact mul_inv_cancel_left₀ (hp i hi).ne' _
  rw [← he, ← Matrix.mul_assoc, hra]

/-- The positive lower cutoff permits transfer of the left support relation.
The right projection retains the full kernel of B. -/
theorem bands [Nonempty d] {A B R : Matrix d d ℂ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hra : R * A = A) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    ∃ P Q : Matrix d d ℂ, Band A P u v ∧ Band B Q 0 v ∧ R * P = P ∧
      P.trace.re = above (singular A) u - above (singular A) v ∧
      (1 - Q).trace.re = above (singular B) v := by
  let p : d → ℝ := fun i => if u < singular A i ∧ singular A i ≤ v then 1 else 0
  let q : d → ℝ := fun i => if v < singular B i then 0 else 1
  refine ⟨bandLift A p, bandLift B q, ?_, ?_, ?_, ?_, ?_⟩
  · apply bandLift_band ha
    intro i
    by_cases h : u < singular A i ∧ singular A i ≤ v
    · exact Or.inr ⟨if_pos h, h.1.le, h.2⟩
    · exact Or.inl (if_neg h)
  · apply bandLift_band hb
    intro i
    by_cases h : v < singular B i
    · exact Or.inl (if_pos h)
    · exact Or.inr ⟨if_neg h, Real.sqrt_nonneg _, le_of_not_gt h⟩
  · apply band_support ha hra
    intro i hi
    by_cases h : u < singular A i ∧ singular A i ≤ v
    · exact hu.trans h.1
    · exact (hi (if_neg h)).elim
  · rw [bandLift_trace, above, above, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : v < singular A i
    · simp [p, h, huv.trans_lt h, h.not_ge]
    · simp [p, h, le_of_not_gt h]
  · rw [trace_sub, Complex.sub_re, trace_one, Complex.natCast_re, bandLift_trace, above]
    have hc : (Fintype.card d : ℝ) = ∑ _i : d, (1 : ℝ) := by simp
    rw [hc, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : v < singular B i <;> simp [q, h]

end Pisier.Transfer
