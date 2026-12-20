import Frame.Basic

/-! Normalize a finite frame by the inverse of the positive square root of its Gram. -/

noncomputable section
namespace Pisier
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {ι ω : Type} [Fintype ι] [Fintype ω]

private theorem normalizer_gram (R : Matrix ω ι ℂ) (T : Matrix ι ι ℂ) :
    (R * T)ᴴ * (R * T) = Tᴴ * (Rᴴ * R) * T := by
  simp only [conjTranspose_mul, Matrix.mul_assoc]

private theorem frame_compress (T : Matrix ι ι ℂ) {d : ℝ} (hd : 0 ≤ d)
    {A B : Matrix ι ι ℂ} (h : A ≤ B) :
    d • (Tᴴ * A * T) ≤ d • (Tᴴ * B * T) := by
  have ht := ((Matrix.le_iff.mp h).conjTranspose_mul_mul_same T).smul hd
  rw [Matrix.mul_sub, Matrix.sub_mul, smul_sub] at ht
  exact Matrix.le_iff.mpr ht

variable [DecidableEq ι]

omit [Fintype ι] in
private theorem frame_pos {A : Matrix ι ι ℂ} {a : ℝ} (ha : 0 < a)
    (h : a • (1 : Matrix ι ι ℂ) ≤ A) : A.PosDef := by
  have hpos : (a • (1 : Matrix ι ι ℂ)).PosDef := by
    rw [← diagonal_one, ← diagonal_smul, posDef_diagonal_iff]
    intro i
    rw [Pi.smul_apply, Complex.real_smul, mul_one, Complex.zero_lt_real]
    exact ha
  have hp := Matrix.PosDef.posSemidef_add (Matrix.le_iff.mp h) hpos
  rw [sub_add_cancel] at hp
  exact hp

/-- The right factor √M (Rᴴ R)⁻¹ᐟ². The positive lower bound guarantees
that the square root is invertible in the theorem below. -/
def frameNormalizer (R : Matrix ω ι ℂ) (M : ℝ) : Matrix ι ι ℂ :=
  Real.sqrt M • (CFC.sqrt (Rᴴ * R))⁻¹

/-- The normalized frame has orthogonal columns of squared length M.
The estimates for the right factor follow by compressing the original frame bounds. -/
theorem frameNormalizer_spec (R : Matrix ω ι ℂ) (a c M : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hM : 0 < M)
    (hl : a • (1 : Matrix ι ι ℂ) ≤ Rᴴ * R)
    (hu : Rᴴ * R ≤ c • (1 : Matrix ι ι ℂ)) :
    let T := frameNormalizer R M
    (R * T)ᴴ * (R * T) = M • (1 : Matrix ι ι ℂ) ∧
      (M / c) • (1 : Matrix ι ι ℂ) ≤ Tᴴ * T ∧
      Tᴴ * T ≤ (M / a) • (1 : Matrix ι ι ℂ) := by
  intro T
  let S := CFC.sqrt (Rᴴ * R)
  have hp := frame_pos ha hl
  have hS : Sᴴ * S = Rᴴ * R := by
    have hS0 : 0 ≤ S := CFC.sqrt_nonneg _
    rw [(Matrix.nonneg_iff_posSemidef.mp hS0).1.eq]
    exact CFC.sqrt_mul_sqrt_self _ hp.posSemidef.nonneg
  have hST : S * T = Real.sqrt M • (1 : Matrix ι ι ℂ) := by
    have hs : IsUnit S := (CFC.isUnit_sqrt_iff _ hp.posSemidef.nonneg).mpr hp.isUnit
    change S * (Real.sqrt M • S⁻¹) = _
    rw [Matrix.mul_smul, S.mul_nonsing_inv (S.isUnit_iff_isUnit_det.mp hs)]
  have hT : Tᴴ * (Rᴴ * R) * T = M • (1 : Matrix ι ι ℂ) := by
    calc
      _ = Tᴴ * (Sᴴ * S) * T := by rw [hS]
      _ = (S * T)ᴴ * (S * T) := (normalizer_gram S T).symm
      _ = _ := by
        rw [hST, conjTranspose_smul, star_trivial, conjTranspose_one, Matrix.smul_mul,
          Matrix.one_mul, smul_smul, Real.mul_self_sqrt hM.le]
  refine ⟨(normalizer_gram R T).trans hT, ?_, ?_⟩
  · have h := frame_compress T (inv_nonneg.mpr hc.le) hu
    rw [hT, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, inv_smul_smul₀ hc.ne',
      smul_smul, mul_comm c⁻¹, ← div_eq_mul_inv] at h
    exact h
  · have h := frame_compress T (inv_nonneg.mpr ha.le) hl
    rw [hT, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, inv_smul_smul₀ ha.ne',
      smul_smul, mul_comm a⁻¹, ← div_eq_mul_inv] at h
    exact h

theorem normalize_frame (R : Matrix ω ι ℂ) (a c M : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hM : 0 < M)
    (hl : a • (1 : Matrix ι ι ℂ) ≤ Rᴴ * R)
    (hu : Rᴴ * R ≤ c • (1 : Matrix ι ι ℂ)) :
    ∃ T : Matrix ι ι ℂ, (R * T)ᴴ * (R * T) = M • (1 : Matrix ι ι ℂ) ∧
      (M / c) • (1 : Matrix ι ι ℂ) ≤ Tᴴ * T ∧
      Tᴴ * T ≤ (M / a) • (1 : Matrix ι ι ℂ) :=
  ⟨frameNormalizer R M, frameNormalizer_spec R a c M ha hc hM hl hu⟩

end Pisier
