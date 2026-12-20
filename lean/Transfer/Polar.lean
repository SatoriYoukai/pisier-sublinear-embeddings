import Transfer.Basic

/-! Polar decomposition of a square complex matrix, including singular matrices. -/

noncomputable section
namespace Pisier.Transfer
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]

-- Invert only on the support of A. At a zero eigenvalue the equation is 0 = 0.
private theorem polar_inverse {A : Matrix d d ℂ} (ha : 0 ≤ A) :
    ∃ E : Matrix d d ℂ, 0 ≤ E ∧ A * A * E = A := by
  let e := ha.posSemidef.1.eigenvalues
  let D := diagonal (fun i => (e i : ℂ))
  let J := diagonal (fun i => (((e i)⁻¹ : ℝ) : ℂ))
  let φ := Unitary.conjStarAlgAut ℝ (Matrix d d ℂ) ha.posSemidef.1.eigenvectorUnitary
  have hd : A = φ D := by
    simpa only [φ, D, e, Unitary.conjStarAlgAut_apply, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using ha.posSemidef.1.spectral_theorem
  have hj : 0 ≤ J := by
    apply Matrix.nonneg_iff_posSemidef.mpr
    apply posSemidef_diagonal_iff.mpr
    intro i
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr (ha.posSemidef.eigenvalues_nonneg i))
  have hdd : D * D * J = D := by
    unfold D J
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    apply congrArg diagonal
    funext i
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_assoc]
    by_cases hi : e i = 0
    · simp [hi]
    · rw [mul_inv_cancel₀ hi, mul_one]
  refine ⟨φ J, ?_, ?_⟩
  · simpa only [map_zero] using (OrderIsoClass.map_le_map_iff φ).mpr hj
  · rw [hd, ← map_mul, ← map_mul, hdd]

private theorem polar_contract {U : Matrix d d ℂ} (h : U * Uᴴ * U = U) :
    U * Uᴴ ≤ 1 ∧ Uᴴ * U ≤ 1 := by
  constructor
  · have hi : (U * Uᴴ) * (U * Uᴴ) = U * Uᴴ := by
      rw [← Matrix.mul_assoc (U * Uᴴ) U Uᴴ, h]
    exact (isStarProjection_iff'.mpr ⟨hi, (isHermitian_mul_conjTranspose_self U).eq⟩).le_one
  · have hi : (Uᴴ * U) * (Uᴴ * U) = Uᴴ * U := by
      rw [Matrix.mul_assoc Uᴴ U (Uᴴ * U), ← Matrix.mul_assoc U Uᴴ U, h]
    exact (isStarProjection_iff'.mpr ⟨hi, (isHermitian_conjTranspose_mul_self U).eq⟩).le_one

/-- A partial isometry attaining both positive square roots. No rank or
invertibility hypothesis on W is needed. -/
theorem polar_exists (W : Matrix d d ℂ) :
    ∃ U : Matrix d d ℂ, U * Uᴴ ≤ 1 ∧ Uᴴ * U ≤ 1 ∧
      Uᴴ * W = CFC.sqrt (Wᴴ * W) ∧ W * Uᴴ = CFC.sqrt (W * Wᴴ) ∧
      CFC.sqrt (W * Wᴴ) * U = W := by
  let A := CFC.sqrt (W * Wᴴ)
  have ha : 0 ≤ A := CFC.sqrt_nonneg _
  have hA : Aᴴ = A := ha.posSemidef.isHermitian.eq
  have ha2 : A * A = W * Wᴴ :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose W).nonneg
  obtain ⟨E, he, hAE⟩ := polar_inverse ha
  have hE : Eᴴ = E := he.posSemidef.isHermitian.eq
  let U := E * W
  have hwu : W * Uᴴ = A := by
    unfold U
    rw [conjTranspose_mul, hE, ← Matrix.mul_assoc, ← ha2, hAE]
  have huw : U * Wᴴ = A := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hA] using
      congrArg (fun M : Matrix d d ℂ => Mᴴ) hwu
  have hau : A * U = W := by
    have hker : (A * E - 1) * W = 0 := by
      apply (Matrix.mul_self_mul_conjTranspose_eq_zero W (A * E - 1)).mp
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc A E (W * Wᴴ),
        ← Matrix.mul_assoc E W Wᴴ]
      change A * (U * Wᴴ) - W * Wᴴ = 0
      rw [huw, ha2, sub_self]
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, Matrix.mul_assoc] at hker
    exact hker
  have hu : U * Uᴴ * U = U := by
    change E * W * Uᴴ * U = E * W
    rw [Matrix.mul_assoc E W Uᴴ, hwu, Matrix.mul_assoc, hau]
  obtain ⟨hl, hr⟩ := polar_contract hu
  refine ⟨U, hl, hr, ?_, hwu, hau⟩
  have hp : 0 ≤ Uᴴ * W := by
    unfold U
    rw [conjTranspose_mul, hE]
    exact (he.posSemidef.conjTranspose_mul_mul_same W).nonneg
  have hua : Uᴴ * A = Wᴴ := by
    simpa only [conjTranspose_mul, hA] using congrArg (fun M : Matrix d d ℂ => Mᴴ) hau
  symm
  refine CFC.sqrt_unique ?_ hp
  rw [← Matrix.mul_assoc (Uᴴ * W) Uᴴ W, Matrix.mul_assoc Uᴴ W Uᴴ, hwu, hua]

end Pisier.Transfer
