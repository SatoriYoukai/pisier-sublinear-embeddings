import Transfer.Basic

/-! Work in the very same eigenbasis of AAᴴ used to define the singular values. -/

noncomputable section
namespace Pisier.Transfer
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]

def bandLift (A : Matrix d d ℂ) (p : d → ℝ) : Matrix d d ℂ :=
  Unitary.conjStarAlgAut ℝ (Matrix d d ℂ)
    (isHermitian_mul_conjTranspose_self A).eigenvectorUnitary
    (diagonal fun i => (p i : ℂ))

theorem bandLift_trace (A : Matrix d d ℂ) (p : d → ℝ) :
    (bandLift A p).trace.re = ∑ i, p i := by
  rw [bandLift, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, Matrix.one_mul, trace_diagonal]
  simp only [Complex.re_sum, Complex.ofReal_re]

theorem bandLift_mul (A : Matrix d d ℂ) (p q : d → ℝ) :
    bandLift A p * bandLift A q = bandLift A (fun i => p i * q i) := by
  unfold bandLift
  rw [← map_mul, diagonal_mul_diagonal]
  simp only [Complex.ofReal_mul]

private theorem bandLift_adj (A : Matrix d d ℂ) (p : d → ℝ) :
    (bandLift A p)ᴴ = bandLift A p := by
  unfold bandLift
  rw [← star_eq_conjTranspose, ← map_star, star_eq_conjTranspose, diagonal_conjTranspose]
  apply congrArg (Unitary.conjStarAlgAut ℝ (Matrix d d ℂ)
    (isHermitian_mul_conjTranspose_self A).eigenvectorUnitary)
  apply congrArg diagonal
  funext i
  simp

private theorem bandLift_smul (A : Matrix d d ℂ) (c : ℝ) (p : d → ℝ) :
    c • bandLift A p = bandLift A (fun i => c * p i) := by
  unfold bandLift
  rw [← map_smul, ← diagonal_smul]
  apply congrArg (Unitary.conjStarAlgAut ℝ (Matrix d d ℂ)
    (isHermitian_mul_conjTranspose_self A).eigenvectorUnitary)
  apply congrArg diagonal
  funext i
  rw [Pi.smul_apply, Complex.real_smul, Complex.ofReal_mul]

private theorem bandLift_le (A : Matrix d d ℂ) {p q : d → ℝ} (h : ∀ i, p i ≤ q i) :
    bandLift A p ≤ bandLift A q := by
  unfold bandLift
  rw [Matrix.le_iff, ← map_sub, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  rw [diagonal_sub, posSemidef_diagonal_iff]
  intro i
  exact sub_nonneg.mpr (Complex.real_le_real.mpr (h i))

/-- On a positive matrix the square root of AAᴴ recovers A, with the original
singular-value indexing even when A has repeated eigenvalues. -/
theorem bandLift_singular {A : Matrix d d ℂ} (ha : 0 ≤ A) :
    bandLift A (singular A) = A := by
  have hp := posSemidef_self_mul_conjTranspose A
  calc
    _ = CFC.sqrt (A * Aᴴ) := by
      rw [CFC.sqrt_eq_real_sqrt _ hp.nonneg,
        cfcₙ_eq_cfc Real.continuous_sqrt.continuousOn Real.sqrt_zero,
        hp.1.cfc_eq, Matrix.IsHermitian.cfc]
      simp only [bandLift, singular, Unitary.conjStarAlgAut_apply, Function.comp_def,
        RCLike.ofReal_eq_complex_ofReal]
    _ = A := by rw [ha.posSemidef.isHermitian.eq, CFC.sqrt_mul_self _ ha]

theorem bandLift_band {A : Matrix d d ℂ} (ha : 0 ≤ A) {u v : ℝ} (p : d → ℝ)
    (hp : ∀ i, p i = 0 ∨ (p i = 1 ∧ u ≤ singular A i ∧ singular A i ≤ v)) :
    Band A (bandLift A p) u v := by
  have h := bandLift_mul A (singular A) p
  rw [bandLift_singular ha] at h
  refine ⟨bandLift_adj A p, ?_, ?_, ?_, ?_⟩
  · rw [bandLift_mul]
    apply congrArg (bandLift A)
    funext i
    rcases hp i with e | ⟨e, _, _⟩ <;> simp [e]
  · have h' := bandLift_mul A p (singular A)
    rw [bandLift_singular ha] at h'
    rw [h, h']
    exact congrArg (bandLift A) (funext fun i => mul_comm _ _)
  · rw [h, bandLift_smul]
    apply bandLift_le
    intro i
    rcases hp i with e | ⟨e, hlo, _⟩
    · simp [e]
    · simpa only [e, mul_one] using hlo
  · rw [h, bandLift_smul]
    apply bandLift_le
    intro i
    rcases hp i with e | ⟨e, _, hhi⟩
    · simp [e]
    · simpa only [e, mul_one] using hhi

end Pisier.Transfer
