import Transfer.Basic

/-! Reflection of the two factors and homogeneity of finite trace moments. -/

noncomputable section
namespace Pisier.Transfer
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {ι ω d : Type} [Fintype ι]

theorem act_transpose (F : Matrix ω ι ℂ) (Z : ι → Matrix d d ℂ) (s : ω) :
    act F (fun i => (Z i)ᵀ) s = (act F Z s)ᵀ := by
  simp only [act, Matrix.transpose_sum, Matrix.transpose_smul]

variable [Fintype d]

theorem row_transpose (X : ι → Matrix d d ℂ) :
    row (fun i => (X i)ᵀ) = (col X)ᵀ := by
  simp only [row, col, Matrix.transpose_sum, Matrix.transpose_mul,
    Matrix.conjTranspose_transpose_eq_transpose_conjTranspose]

theorem col_transpose (X : ι → Matrix d d ℂ) :
    col (fun i => (X i)ᵀ) = (row X)ᵀ := by
  simp only [row, col, Matrix.transpose_sum, Matrix.transpose_mul,
    Matrix.conjTranspose_transpose_eq_transpose_conjTranspose]

omit [Fintype d] in
private theorem transpose_le_one [DecidableEq d] {T : Matrix d d ℂ} (h : T ≤ 1) : Tᵀ ≤ 1 := by
  rw [Matrix.le_iff]
  simpa only [Matrix.transpose_sub, Matrix.transpose_one] using
    (Matrix.le_iff.mp h).transpose

-- Taking the adjoint first gives saturation on the opposite side.
private theorem reflect_saturation {T H : Matrix d d ℂ} (hT : Tᴴ = T)
    (hH : 0 ≤ H) (h : T * H = H) : Tᵀ * Hᵀ = Hᵀ := by
  have hs := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul, hT, hH.posSemidef.1.eq] at hs
  rw [← Matrix.transpose_mul, hs]

variable [DecidableEq d]

theorem factor_transpose {Z X : ι → Matrix d d ℂ} {A B : Matrix d d ℂ}
    (h : Factor Z A B X) : Factor (fun i => (Z i)ᵀ) Bᵀ Aᵀ (fun i => (X i)ᵀ) := by
  refine ⟨h.right.posSemidef.transpose.nonneg, h.left.posSemidef.transpose.nonneg,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [row_transpose]
    exact transpose_le_one h.cle
  · rw [col_transpose]
    exact transpose_le_one h.rle
  · intro i
    rw [h.eqn i, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, add_comm]
  · rw [row_transpose]
    refine reflect_saturation ?_ h.right h.csat
    simp only [col, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  · rw [col_transpose]
    refine reflect_saturation ?_ h.left h.rsat
    simp only [row, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]

/-- On a finite spectrum every real function can be used, including negative powers. -/
theorem moment_transpose (q : ℝ) (D : Matrix d d ℂ) : moment q Dᵀ = moment q D := by
  have h₁ := Matrix.isHermitian_mul_conjTranspose_self Dᵀ
  have h₂ := Matrix.isHermitian_mul_conjTranspose_self D
  have he : h₁.eigenvalues = h₂.eigenvalues := by
    apply (h₁.eigenvalues_eq_eigenvalues_iff h₂).mpr
    rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,
      ← Matrix.transpose_mul, Matrix.charpoly_transpose, Matrix.charpoly_mul_comm]
  simp only [moment, power, Matrix.trace_eq_neg_charpoly_nextCoeff,
    h₁.charpoly_cfc_eq, h₂.charpoly_cfc_eq, he]

private theorem scale_power (q : ℝ) {A : Matrix d d ℂ} (hA : 0 ≤ A)
    (b : ℝ) (hb : 0 ≤ b) : power q (b • A) = b ^ q * power q A := by
  have hc : cfc (fun t : ℝ => t ^ q) (b • A) =
      b ^ q • cfc (fun t : ℝ => t ^ q) A := by
    rw [← cfc_comp_const_mul b (fun t : ℝ => t ^ q) A
          ((A.finite_real_spectrum.image _).continuousOn _) hA.posSemidef.1.isSelfAdjoint,
        ← cfc_const_mul (b ^ q) (fun t : ℝ => t ^ q) A
          (A.finite_real_spectrum.continuousOn _)]
    apply cfc_congr
    intro t ht
    exact Real.mul_rpow hb (spectrum_nonneg_of_nonneg hA ht)
  unfold power
  rw [hc, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]

theorem moment_scale (q : ℝ) (D : Matrix d d ℂ) (a : ℝ) (ha : 0 < a) :
    moment q (a • D) = a ^ q * moment q D := by
  have he : (a * a) ^ (q / 2) = a ^ q := by
    rw [← sq, ← Real.rpow_two, ← Real.rpow_mul ha.le, show 2 * (q / 2) = q by ring]
  unfold moment
  rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, scale_power _ (Matrix.posSemidef_self_mul_conjTranspose D).nonneg _
      (mul_nonneg ha.le ha.le), he]

end Pisier.Transfer
