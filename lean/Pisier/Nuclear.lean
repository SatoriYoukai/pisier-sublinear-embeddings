import Pisier.Factors

/-! Nuclear norm and balanced factors for the rectangular trace estimate. -/

noncomputable section
namespace Pisier
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]

/-- Sum of the singular values with ordinary trace normalization. -/
def nuclear (X : Matrix m n ℂ) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues i)

theorem nuclear_nonneg (X : Matrix m n ℂ) : 0 ≤ nuclear X :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem nuclear_eq_trace_sqrt (X : Matrix m n ℂ) :
    nuclear X = (CFC.sqrt (X * Xᴴ)).trace.re := by
  have hp := posSemidef_self_mul_conjTranspose X
  rw [CFC.sqrt_eq_real_sqrt _ hp.nonneg,
    cfcₙ_eq_cfc Real.continuous_sqrt.continuousOn Real.sqrt_zero,
    hp.1.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, trace_diagonal]
  simp only [nuclear, Complex.re_sum, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re]

/- Adjoining 1 makes the set nonempty even if the matrix has rank zero. -/
omit [DecidableEq m] in
private theorem nuclear_gap (e : m → ℝ) (he : ∀ i, 0 ≤ e i) :
    ∃ L H : ℝ, 0 < L ∧ 0 ≤ H ∧ ∀ i, e i = 0 ∨ L ^ 2 ≤ e i ∧ e i ≤ H ^ 2 := by
  let S := insert (1 : ℝ) ((Finset.univ.image e).filter (fun x => 0 < x))
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  have hpos (x : ℝ) (hx : x ∈ S) : 0 < x := by
    rcases Finset.mem_insert.mp hx with h | h
    · exact h.symm ▸ zero_lt_one
    · exact (Finset.mem_filter.mp h).2
  have hl := hpos _ (S.min'_mem hS)
  have hh := hpos _ (S.max'_mem hS)
  refine ⟨Real.sqrt (S.min' hS), Real.sqrt (S.max' hS),
    Real.sqrt_pos.mpr hl, Real.sqrt_nonneg _, ?_⟩
  intro i
  rcases (he i).eq_or_lt with hi | hi
  · exact Or.inl hi.symm
  right
  have hiS : e i ∈ S := Finset.mem_insert_of_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hi⟩)
  rw [Real.sq_sqrt hl.le, Real.sq_sqrt hh.le]
  exact ⟨S.min'_le _ hiS, S.le_max' _ hiS⟩

/-- The first factor has Hilbert--Schmidt energy equal to the nuclear norm.
The Gram of the second factor has the same Hilbert--Schmidt energy as X. -/
theorem nuclear_factors (X : Matrix m n ℂ) :
    ∃ (A : Matrix m m ℂ) (B : Matrix n m ℂ),
      X = A * Bᴴ ∧ hs A = nuclear X ∧ hs (B * Bᴴ) = hs X := by
  classical
  obtain ⟨L, H, hL, hH, hg⟩ := nuclear_gap _ (eigenvalues_self_mul_conjTranspose_nonneg X)
  obtain ⟨A, B, hx, hab, _, _⟩ := balanced_factors X hL hH hg
  have hleft : X * Xᴴ = (A * Aᴴ) * (A * Aᴴ) := by
    rw [hx, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc A Bᴴ (B * Aᴴ),
      ← Matrix.mul_assoc Bᴴ B Aᴴ, ← hab]
    simp only [Matrix.mul_assoc]
  have hright : Xᴴ * X = (B * Bᴴ) * (B * Bᴴ) := by
    rw [hx, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc B Aᴴ (A * Bᴴ),
      ← Matrix.mul_assoc Aᴴ A Bᴴ, hab]
    simp only [Matrix.mul_assoc]
  refine ⟨A, B, hx, ?_, ?_⟩
  · rw [hs, nuclear_eq_trace_sqrt, hleft,
      CFC.sqrt_mul_self _ (posSemidef_self_mul_conjTranspose A).nonneg]
  · rw [hs, hs, conjTranspose_mul, conjTranspose_conjTranspose, trace_mul_comm X, hright]

end Pisier
