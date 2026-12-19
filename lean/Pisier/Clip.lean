import Pisier.Cut
import Pisier.Gram
import Pisier.Pack

/-! Approximate a sum of rectangular products with a prescribed upper cutoff. -/

noncomputable section
namespace Pisier
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {ι m n k : Type} [Fintype ι] [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq m] [DecidableEq k]

/-- The error is proportional to the sum of the two squared Gram defects.
There is no loss depending on the number of columns or either ambient dimension. -/
theorem clip_product (A : Matrix m k ℂ) (B : Matrix n k ℂ) (D E : Matrix k k ℂ)
    (H : ℝ) (hd : D ≤ H • (1 : Matrix k k ℂ)) (he : E ≤ H • (1 : Matrix k k ℂ)) :
    ∃ W : Matrix m n ℂ, W * Wᴴ ≤ (4 * H ^ 2) • (1 : Matrix m m ℂ) ∧
      hs (A * Bᴴ - W) ≤ 2 * (hs (Aᴴ * A - D) + hs (Bᴴ * B - E)) := by
  obtain ⟨P, hp, hi, high, low⟩ := spectral_cut (A * Bᴴ) (4 * H ^ 2)
    (mul_nonneg (by norm_num) (sq_nonneg _))
  refine ⟨_, low, ?_⟩
  rw [sub_sub_cancel]
  linarith only [high, gram_projection A B D E H hd he P hp hi]

omit [Fintype m] [DecidableEq m] [DecidableEq k] in
private theorem phase_left (z : ℂ) (hz : ‖z‖ = 1) (X : Matrix m k ℂ) :
    z • X * (z • X)ᴴ = X * Xᴴ := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
    Complex.ofReal_one, one_smul]

omit [Fintype k] [DecidableEq m] [DecidableEq k] in
private theorem phase_right (z : ℂ) (hz : ‖z‖ = 1) (X : Matrix m k ℂ) :
    (z • X)ᴴ * (z • X) = Xᴴ * X := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_comm (star z), Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    hz, one_pow, Complex.ofReal_one, one_smul]

/-- Each coefficient may have arbitrary unit phase. The error is the ordered
overlap of the two families of positive matrices. -/
theorem clip_sum [DecidableEq ι] (A : ι → Matrix m k ℂ) (B : ι → Matrix n k ℂ)
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) (H : ℝ)
    (ha : ∀ i, (A i)ᴴ * A i ≤ H • (1 : Matrix k k ℂ))
    (hb : ∀ i, (B i)ᴴ * B i ≤ H • (1 : Matrix k k ℂ)) :
    ∃ W : Matrix m n ℂ, W * Wᴴ ≤ (4 * H ^ 2) • (1 : Matrix m m ℂ) ∧
      hs ((∑ i, z i • (A i * (B i)ᴴ)) - W) ≤
        2 * (cross (fun i => A i * (A i)ᴴ) + cross (fun i => B i * (B i)ᴴ)) := by
  obtain ⟨D, hd, hd'⟩ := pack_defect (fun i => z i • A i) H (by
    intro i
    rw [phase_right (z i) (hz i)]
    exact ha i)
  obtain ⟨E, he, he'⟩ := pack_defect B H hb
  obtain ⟨W, hw, h⟩ := clip_product (pack (fun i => z i • A i)) (pack B) D E H hd he
  refine ⟨W, hw, ?_⟩
  rw [hd', he', pack_mul] at h
  simpa only [fun i => phase_left (z i) (hz i) (A i), Matrix.smul_mul] using h

end Pisier
