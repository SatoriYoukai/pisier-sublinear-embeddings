import Transfer.Basic
import Mathlib.LinearAlgebra.Trace

/-! Strict spectral cuts, including the range projection at threshold zero. -/

noncomputable section
namespace Pisier.Transfer
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]

theorem count_projection_rank {P : Matrix d d ℂ} (hi : P * P = P) :
    P.trace.re = (P.rank : ℝ) := by
  have h : IsIdempotentElem P.toLin' := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hi]
  have hp := (LinearMap.isProj_range_iff_isIdempotentElem P.toLin').mpr h
  rw [← Matrix.trace_toLin'_eq, hp.trace, Complex.natCast_re, Matrix.rank,
    Matrix.toLin'_apply']

theorem count_zero_rank (D : Matrix d d ℂ) : count D 0 = (D.rank : ℝ) := by
  have h (i : d) : 0 < singular D i ↔
      (isHermitian_mul_conjTranspose_self D).eigenvalues i ≠ 0 := by
    rw [singular, Real.sqrt_pos]
    exact (eigenvalues_self_mul_conjTranspose_nonneg D i).lt_iff_ne'
  rw [← Matrix.rank_self_mul_conjTranspose D,
    (isHermitian_mul_conjTranspose_self D).rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  simp only [count, above, h, Finset.sum_boole]

private theorem count_diagonal_cut (e : d → ℝ) (v : ℝ) :
    ∃ R : Matrix d d ℂ, Rᴴ = R ∧ R * R = R ∧
      R.trace.re = above (fun i => Real.sqrt (e i)) v ∧
      (1 - R) * diagonal (fun i => (e i : ℂ)) * (1 - R) ≤ v ^ 2 • (1 : Matrix d d ℂ) := by
  let p : d → ℂ := fun i => if v < Real.sqrt (e i) then 1 else 0
  refine ⟨diagonal p, ?_, ?_, ?_, ?_⟩
  · rw [diagonal_conjTranspose]
    apply congrArg diagonal
    funext i
    by_cases h : v < Real.sqrt (e i) <;> simp [p, h]
  · rw [diagonal_mul_diagonal]
    apply congrArg diagonal
    funext i
    by_cases h : v < Real.sqrt (e i) <;> simp [p, h]
  · rw [trace_diagonal, Complex.re_sum, above]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : v < Real.sqrt (e i) <;> simp [p, h]
  · simp only [← Matrix.diagonal_one, diagonal_sub, diagonal_mul_diagonal,
      ← diagonal_smul, Matrix.le_iff, posSemidef_diagonal_iff]
    intro i
    rw [sub_nonneg]
    by_cases h : v < Real.sqrt (e i)
    · simp [p, h, Complex.real_smul]
      rw [← Complex.ofReal_pow, Complex.zero_le_real]
      exact sq_nonneg v
    · simp [p, h, Complex.real_smul]
      rw [← Complex.ofReal_pow, Complex.real_le_real]
      exact (Real.sqrt_le_iff.mp (le_of_not_gt h)).2

/-- The count uses strict inequality. Singular values equal to v stay in the remainder. -/
theorem count_spectral_cut (D : Matrix d d ℂ) (v : ℝ) :
    ∃ R : Matrix d d ℂ, Rᴴ = R ∧ R * R = R ∧ R.trace.re = count D v ∧
      ((1 - R) * D) * ((1 - R) * D)ᴴ ≤ v ^ 2 • (1 : Matrix d d ℂ) := by
  let hA := isHermitian_mul_conjTranspose_self D
  let U := hA.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ (Matrix d d ℂ) U
  let A := diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hdiag : D * Dᴴ = φ A := by
    simpa only [φ, A, U, Unitary.conjStarAlgAut_apply, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hA.spectral_theorem
  have hm {B C : Matrix d d ℂ} (h : B ≤ C) : φ B ≤ φ C := by
    unfold φ
    rw [Matrix.le_iff, ← map_sub, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
    exact (Matrix.le_iff.mp h).mul_mul_conjTranspose_same (U : Matrix d d ℂ)
  obtain ⟨R, hr, hi, ht, hlo⟩ := count_diagonal_cut hA.eigenvalues v
  have hR : (φ R)ᴴ = φ R := by
    rw [← star_eq_conjTranspose, ← map_star, star_eq_conjTranspose, hr]
  refine ⟨φ R, hR, ?_, ?_, ?_⟩
  · rw [← map_mul, hi]
  · unfold φ
    rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
    exact ht
  · have h : φ ((1 - R) * A * (1 - R)) ≤ φ (v ^ 2 • (1 : Matrix d d ℂ)) := hm hlo
    rw [map_mul, map_mul, map_sub, map_smul, map_one, ← hdiag] at h
    rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hR,
      ← Matrix.mul_assoc ((1 - φ R) * D) Dᴴ (1 - φ R), Matrix.mul_assoc (1 - φ R) D Dᴴ]
    exact h

/-- A left support for PR with rank at most that of R. -/
theorem count_product_support (P R : Matrix d d ℂ) (hr : R * R = R) :
    ∃ E : Matrix d d ℂ, Eᴴ = E ∧ E * E = E ∧ E.trace.re ≤ R.trace.re ∧
      (1 - E) * (P * R) = 0 := by
  obtain ⟨E, hE, hi, ht, hlo⟩ := count_spectral_cut (P * R) 0
  refine ⟨E, hE, hi, ?_, ?_⟩
  · rw [ht, count_zero_rank, count_projection_rank hr]
    exact Nat.cast_le.mpr (Matrix.rank_mul_le_right P R)
  · rw [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_smul] at hlo
    exact Matrix.self_mul_conjTranspose_eq_zero.mp
      (le_antisymm hlo (posSemidef_self_mul_conjTranspose _).nonneg)

end Pisier.Transfer
