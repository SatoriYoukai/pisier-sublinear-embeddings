import Pisier.Basic

/-!
A dimension-free energy estimate for clipped products.

No invertibility or matching left/right dimensions are required. The inequality
controls a large spectral tail of AB* by fourth-order Gram defects. All traces
are ordinary traces. The two reference Grams may differ.
-/

noncomputable section
namespace Pisier
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {m n k : Type} [Fintype m] [Fintype n] [Fintype k]

theorem hs_adj (X : Matrix m n ℂ) : hs Xᴴ = hs X := by
  rw [hs, hs, Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]

theorem hs_sub_expand (X Y : Matrix m n ℂ) :
    hs (X - Y) = hs X - 2 * (X * Yᴴ).trace.re + hs Y := by
  have e : (Y * Xᴴ).trace.re = (X * Yᴴ).trace.re := by
    have h := Matrix.trace_conjTranspose (X * Yᴴ)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
    rw [h, Complex.star_def, Complex.conj_re]
  simp only [hs, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.trace_sub, Complex.sub_re, e]
  ring

private theorem young_trace (X Y : Matrix m m ℂ) :
    4 * (X * Y).trace.re ≤ hs X + 4 * hs Y := by
  have h := hs_nonneg (X - (Yᴴ + Yᴴ))
  rw [hs_sub_expand] at h
  have e : hs (Yᴴ + Yᴴ) = 4 * hs Y := by
    rw [← hs_adj Y]
    simp only [hs, Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul,
      Matrix.trace_add, Complex.add_re]
    ring
  rw [e, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_add, Matrix.trace_add, Complex.add_re] at h
  linarith only [h]

private theorem same_gram_energy (Y : Matrix m k ℂ) :
    hs (Yᴴ * Y) = hs (Y * Yᴴ) := by
  simp only [hs, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ Y]
  simp only [Matrix.mul_assoc]

private theorem projection_contract (X : Matrix m n ℂ) (P : Matrix n n ℂ)
    (hp : Pᴴ = P) (hi : P * P = P) : hs (X * P) ≤ hs X := by
  have h := hs_nonneg (X - X * P)
  rw [hs_sub_expand] at h
  have h' : (X * (X * P)ᴴ).trace.re = hs (X * P) := by
    rw [hs, Matrix.conjTranspose_mul, hp, Matrix.mul_assoc X P (P * Xᴴ),
      ← Matrix.mul_assoc P P, hi]
  rw [h'] at h
  linarith only [h]

private theorem trace_compress_bound [DecidableEq k] (Y : Matrix m k ℂ)
    (D : Matrix k k ℂ) (L : ℝ) (hd : D ≤ L • (1 : Matrix k k ℂ)) :
    (Y * D * Yᴴ).trace.re ≤ L * (Y * Yᴴ).trace.re := by
  have h := (Complex.nonneg_iff.mp
    (((Matrix.le_iff.mp hd).mul_mul_conjTranspose_same Y).trace_nonneg)).1
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul] at h
  exact sub_nonneg.mp h

private theorem projected_trace_bound (P : Matrix m m ℂ)
    (hp : Pᴴ = P) (hi : P * P = P) (Y : Matrix m k ℂ)
    (hy : P * Y = Y) (L : ℝ) :
    4 * (L * (Y * Yᴴ).trace.re) ≤ hs (Y * Yᴴ) + 4 * (L ^ 2 * P.trace.re) := by
  have ht : (Y * Yᴴ) * P = Y * Yᴴ := by
    have h := congrArg Matrix.conjTranspose hy
    rw [Matrix.conjTranspose_mul, hp] at h
    rw [Matrix.mul_assoc, h]
  have hL : hs (L • P) = L ^ 2 * P.trace.re := by
    rw [hs, Matrix.conjTranspose_smul, star_trivial, hp, Matrix.smul_mul,
      Matrix.mul_smul, hi, Matrix.trace_smul, Matrix.trace_smul, Complex.smul_re,
      Complex.smul_re, smul_eq_mul, smul_eq_mul, sq, mul_assoc]
  have h := young_trace (Y * Yᴴ) (L • P)
  rw [Matrix.mul_smul, ht, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, hL] at h
  exact h

private theorem product_energy (Y : Matrix m k ℂ) (B : Matrix n k ℂ)
    (D : Matrix k k ℂ) :
    hs (Y * Bᴴ) = ((Yᴴ * Y) * (Bᴴ * B - D)).trace.re + (Y * D * Yᴴ).trace.re := by
  rw [hs, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc (Y * Bᴴ) B, Matrix.mul_assoc Y Bᴴ B, Matrix.trace_mul_cycle,
    Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.trace_mul_cycle Y D Yᴴ,
    sub_add_cancel]

private theorem projected_product [DecidableEq k]
    (P : Matrix m m ℂ) (hp : Pᴴ = P) (hi : P * P = P)
    (Y : Matrix m k ℂ) (hy : P * Y = Y) (B : Matrix n k ℂ)
    (D : Matrix k k ℂ) (L : ℝ) (hd : D ≤ L • (1 : Matrix k k ℂ)) :
    hs (Y * Bᴴ) ≤ hs (Y * Yᴴ) / 2 + hs (Bᴴ * B - D) + L ^ 2 * P.trace.re := by
  have e := young_trace (Yᴴ * Y) (Bᴴ * B - D)
  rw [same_gram_energy] at e
  rw [product_energy Y B D]
  linarith only [e, trace_compress_bound Y D L hd, projected_trace_bound P hp hi Y hy L]

/-- For any orthogonal projection P, the energy of PAB* is at most twice the
natural scale times its rank, plus the two squared Gram defects. -/
theorem gram_projection [DecidableEq k]
    (A : Matrix m k ℂ) (B : Matrix n k ℂ) (D E : Matrix k k ℂ)
    (L : ℝ) (hd : D ≤ L • (1 : Matrix k k ℂ)) (he : E ≤ L • (1 : Matrix k k ℂ))
    (P : Matrix m m ℂ) (hp : Pᴴ = P) (hi : P * P = P) :
    hs (P * (A * Bᴴ)) ≤
      2 * L ^ 2 * P.trace.re + hs (Aᴴ * A - D) + hs (Bᴴ * B - E) := by
  have hy : P * (P * A) = P * A := by rw [← Matrix.mul_assoc, hi]
  have h := projection_contract (P * A * Aᴴ) P hp hi
  have hpa : Aᴴ * P = (P * A)ᴴ := by rw [Matrix.conjTranspose_mul, hp]
  rw [Matrix.mul_assoc (P * A) Aᴴ, hpa] at h
  rw [← Matrix.mul_assoc]
  linarith only [h, projected_product P hp hi (P * A) hy A D L hd,
    projected_product P hp hi (P * A) hy B E L he]

end Pisier
