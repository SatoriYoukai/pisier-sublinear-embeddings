import Transfer.Regular

/-! Trace and norm controls for the regularized minimization problem. -/

noncomputable section
namespace Pisier.Transfer.MinAux
open Matrix
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι d : Type} [Fintype ι] [Fintype d] [DecidableEq d]

/-- A positive matrix has its operator norm among its nonnegative eigenvalues. -/
theorem norm_trace [Nonempty d] {A : Matrix d d ℂ} (hA : 0 ≤ A) :
    ‖A‖ ≤ A.trace.re := by
  have hp := Matrix.nonneg_iff_posSemidef.mp hA
  have h := CStarAlgebra.norm_mem_spectrum_of_nonneg hA
  rw [hp.1.spectrum_real_eq_range_eigenvalues] at h
  obtain ⟨j, hj⟩ := h
  rw [hp.1.trace_eq_sum_eigenvalues, Complex.re_sum, ← hj]
  change hp.1.eigenvalues j ≤ ∑ i, hp.1.eigenvalues i
  exact Finset.single_le_sum (f := hp.1.eigenvalues)
    (fun i _ => hp.eigenvalues_nonneg i) (Finset.mem_univ j)

omit [DecidableEq d] in
theorem row_pos (U : ι → Matrix d d ℂ) : 0 ≤ row U :=
  Finset.sum_nonneg fun i _ => mul_star_self_nonneg (U i)

omit [DecidableEq d] in
theorem col_pos (U : ι → Matrix d d ℂ) : 0 ≤ col U :=
  Finset.sum_nonneg fun i _ => star_mul_self_nonneg (U i)

omit [Fintype d] in
theorem shift_pos {t : ℝ} (ht : 0 ≤ t) : 0 ≤ t • (1 : Matrix d d ℂ) :=
  (Matrix.PosSemidef.one.smul ht).nonneg

/-- Each component of a tuple is controlled by the row Gram operator. -/
theorem tuple_bound (U : ι → Matrix d d ℂ) (R : Matrix d d ℂ) (hR : row U ≤ R) :
    ‖U‖ ≤ Real.sqrt ‖R‖ := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
  have hi : U i * star (U i) ≤ row U :=
    Finset.single_le_sum (f := fun j => U j * star (U j))
      (fun j _ => mul_star_self_nonneg (U j)) (Finset.mem_univ i)
  apply Real.le_sqrt_of_sq_le
  rw [sq, ← CStarRing.norm_self_mul_star]
  exact CStarAlgebra.norm_le_norm_of_nonneg_of_le (mul_star_self_nonneg _) (hi.trans hR)

theorem tuple_unit (U : ι → Matrix d d ℂ) (h : row U ≤ 1) : ‖U‖ ≤ 1 := by
  refine (tuple_bound U _ le_rfl).trans ?_
  have hn := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (row_pos U)).mpr h
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hn

/-- Coercivity uniformly down to regularization parameter zero. -/
theorem cost_bound [Nonempty d] (Z U : ι → Matrix d d ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖U‖ ≤ cost t Z U := by
  have hp := add_nonneg (row_pos U) (shift_pos ht)
  have h : ‖U‖ ≤ ‖rroot t U‖ := by
    rw [rroot, CFC.norm_sqrt _ hp]
    exact tuple_bound U _ (le_add_of_nonneg_right (shift_pos ht))
  have hr : 0 ≤ rroot t U := CFC.sqrt_nonneg _
  have hc : 0 ≤ croot t (Z - U) := CFC.sqrt_nonneg _
  have ht' := (norm_nonneg _).trans (norm_trace hc)
  exact (h.trans (norm_trace hr)).trans (le_add_of_nonneg_right ht')

/-- Remove the left factor from the limiting complementary slackness identity,
including when it is singular. -/
theorem saturate {A R : Matrix d d ℂ} (ha : 0 ≤ A) (hr : R ≤ 1)
    (he : A * R * A = A * A) : R * A = A := by
  let W := CFC.sqrt (1 - R)
  have hw : W * W = 1 - R := CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr hr)
  have hs : star W = W := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq
  have has : star A = A := (IsSelfAdjoint.of_nonneg ha).star_eq
  have hz : W * A = 0 := by
    apply (CStarRing.star_mul_self_eq_zero_iff _).mp
    rw [star_mul, hs, has, ← mul_assoc, mul_assoc A W W, hw, mul_sub,
      mul_one, sub_mul, he, sub_self]
  have hz' : (1 - R) * A = 0 := by rw [← hw, mul_assoc, hz, mul_zero]
  rw [sub_mul, one_mul, sub_eq_zero] at hz'
  exact hz'.symm

end Pisier.Transfer.MinAux
