import Pisier.Basic

/-! Spectral truncation on the row index of a rectangular complex matrix. -/

noncomputable section
namespace Pisier
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]

/- Keep the eigenvalues at least θ. Both estimates are in the Loewner order. -/
private theorem cut_diagonal (e : m → ℝ) (θ : ℝ) (hθ : 0 ≤ θ) :
    ∃ D : Matrix m m ℂ, Dᴴ = D ∧ D * D = D ∧
      θ • D ≤ D * diagonal (fun i => (e i : ℂ)) * D ∧
      (1 - D) * diagonal (fun i => (e i : ℂ)) * (1 - D) ≤ θ • (1 : Matrix m m ℂ) := by
  let d : m → ℂ := fun i => if θ ≤ e i then 1 else 0
  refine ⟨diagonal d, ?_, ?_, ?_, ?_⟩
  · rw [diagonal_conjTranspose]
    apply congrArg diagonal
    funext i
    by_cases h : θ ≤ e i <;> simp [d, h]
  · rw [diagonal_mul_diagonal]
    apply congrArg diagonal
    funext i
    by_cases h : θ ≤ e i <;> simp [d, h]
  · rw [Matrix.le_iff, diagonal_mul_diagonal, diagonal_mul_diagonal,
      ← diagonal_smul, diagonal_sub, posSemidef_diagonal_iff]
    intro i
    rw [sub_nonneg]
    by_cases h : θ ≤ e i <;> simp [d, h, Complex.real_smul]
  · simp only [← Matrix.diagonal_one, diagonal_sub, diagonal_mul_diagonal,
      ← diagonal_smul, Matrix.le_iff, posSemidef_diagonal_iff]
    intro i
    rw [sub_nonneg]
    by_cases h : θ ≤ e i
    · simp [d, h, Complex.real_smul, hθ]
    · simpa [d, h, Complex.real_smul] using (le_of_not_ge h)

private theorem cut_conjugate_mono (U : unitary (Matrix m m ℂ))
    {A B : Matrix m m ℂ} (h : A ≤ B) :
    Unitary.conjStarAlgAut ℝ _ U A ≤ Unitary.conjStarAlgAut ℝ _ U B := by
  rw [Matrix.le_iff, ← map_sub, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  exact (Matrix.le_iff.mp h).mul_mul_conjTranspose_same (U : Matrix m m ℂ)

omit [DecidableEq m] in
private theorem cut_gram (X : Matrix m n ℂ) (B : Matrix m m ℂ) (hB : Bᴴ = B) :
    B * X * (B * X)ᴴ = B * (X * Xᴴ) * B := by
  rw [conjTranspose_mul, hB, ← Matrix.mul_assoc (B * X) Xᴴ B, Matrix.mul_assoc B X Xᴴ]

/-- Project onto the spectral subspace of XXᴴ above the threshold, including equality.
The discarded part has Gram bounded by θI, and the retained energy pays for θ times
the trace of the projection. -/
theorem spectral_cut (X : Matrix m n ℂ) (θ : ℝ) (hθ : 0 ≤ θ) :
    ∃ P : Matrix m m ℂ, Pᴴ = P ∧ P * P = P ∧ θ * P.trace.re ≤ hs (P * X) ∧
      (X - P * X) * (X - P * X)ᴴ ≤ θ • (1 : Matrix m m ℂ) := by
  let hA := isHermitian_mul_conjTranspose_self X
  let U := hA.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ (Matrix m m ℂ) U
  let A := diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hdiag : X * Xᴴ = φ A := by
    simpa only [φ, A, U, Unitary.conjStarAlgAut_apply, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hA.spectral_theorem
  obtain ⟨D, hD, hDD, hhi, hlo⟩ := cut_diagonal hA.eigenvalues θ hθ
  have hP : (φ D)ᴴ = φ D := by
    rw [← star_eq_conjTranspose, ← map_star, star_eq_conjTranspose, hD]
  refine ⟨φ D, hP, ?_, ?_, ?_⟩
  · rw [← map_mul, hDD]
  · have high : φ (θ • D) ≤ φ (D * A * D) := cut_conjugate_mono U hhi
    rw [map_smul, map_mul, map_mul, ← hdiag, ← cut_gram X (φ D) hP] at high
    have ht := (Matrix.le_iff.mp high).trace_nonneg
    rw [trace_sub, sub_nonneg, trace_smul] at ht
    simpa only [Complex.smul_re, smul_eq_mul, hs] using (Complex.le_def.mp ht).1
  · have low : φ ((1 - D) * A * (1 - D)) ≤ φ (θ • (1 : Matrix m m ℂ)) :=
      cut_conjugate_mono U hlo
    have hQ : (1 - φ D)ᴴ = 1 - φ D := by rw [conjTranspose_sub, conjTranspose_one, hP]
    rw [map_mul, map_mul, map_sub, map_smul, map_one, ← hdiag,
      ← cut_gram X (1 - φ D) hQ, Matrix.sub_mul, Matrix.one_mul] at low
    exact low

end Pisier
