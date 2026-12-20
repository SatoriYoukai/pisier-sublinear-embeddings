import Transfer.Moments

/-! The forward estimate uses two applications of trace concavity. -/

noncomputable section
namespace Pisier.Transfer
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]

private theorem power_roots (p : ℝ) {A : Matrix d d ℂ} (ha : A.IsHermitian) :
    power p A = (A.charpoly.roots.map (fun z : ℂ => z.re ^ p)).sum := by
  rw [power_eq_sum p ha, ha.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  simp only [Function.comp_def, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re,
    Finset.sum_map_val]

private theorem power_diag (p : ℝ) {A B : Matrix d d ℂ} (ha : A.IsHermitian)
    (hb : B.IsHermitian) :
    power p (fromBlocks A 0 0 B) = power p A + power p B := by
  have hd : (fromBlocks A 0 0 B).IsHermitian := ha.fromBlocks conjTranspose_zero hb
  rw [power_roots _ hd, power_roots _ ha, power_roots _ hb, charpoly_fromBlocks_zero₁₂,
    Polynomial.roots_mul (mul_ne_zero A.charpoly_monic.ne_zero B.charpoly_monic.ne_zero),
    Multiset.map_add, Multiset.sum_add]

private theorem moment_block (q : ℝ) (X Y : Matrix d d ℂ) :
    moment q (fromBlocks X Y 0 (0 : Matrix d d ℂ))ᴴ =
      power (q / 2) (X * Xᴴ + Y * Yᴴ) + power (q / 2) (0 : Matrix d d ℂ) := by
  rw [moment_star, moment]
  simp only [fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_zero,
    Matrix.zero_mul, Matrix.mul_zero, add_zero]
  exact power_diag _ ((isHermitian_mul_conjTranspose_self X).add
    (isHermitian_mul_conjTranspose_self Y)) isHermitian_zero

theorem moment_jensen {ω : Type} [Fintype ω] [Nonempty ω] {q : ℝ}
    (hq : 1 ≤ q) (hq2 : q < 2) (X : ω → Matrix d d ℂ) {A : Matrix d d ℂ}
    (_ha : 0 ≤ A) (hs : (∑ s, X s * (X s)ᴴ) = (Fintype.card ω : ℝ) • A) :
    Scalar.avg (fun s => moment q (X s)) ≤ power (q / 2) A := by
  have hc : (Fintype.card ω : ℝ) ≠ 0 := by positivity
  have hw : (∑ _s : ω, (Fintype.card ω : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc]
  have h := (power_concave (d := d) (p := q / 2) (by linarith) (by linarith)).le_map_sum
    (p := fun s => X s * (X s)ᴴ) (w := fun _ => (Fintype.card ω : ℝ)⁻¹)
    (fun _ _ => by positivity) hw (fun s _ => (posSemidef_self_mul_conjTranspose (X s)).nonneg)
  rw [← Finset.smul_sum, ← Finset.smul_sum, hs, inv_smul_smul₀ hc] at h
  rw [Scalar.avg, div_eq_mul_inv, mul_comm]
  exact h

private theorem moment_pair {q : ℝ} (hq : 1 ≤ q) (hq2 : q < 2)
    (X Y A : Matrix d d ℂ) (hs : X * Xᴴ + Y * Yᴴ = A + A) :
    moment q X + moment q Y ≤ 2 * power (q / 2) A := by
  have hn : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hm : (1 / 2 : ℝ) • (X * Xᴴ) + (1 / 2 : ℝ) • (Y * Yᴴ) = A := by
    rw [← smul_add, hs, smul_add, ← add_smul, hn, one_smul]
  have h := (power_concave (d := d) (p := q / 2) (by linarith) (by linarith)).2
    (Set.mem_Ici.mpr (posSemidef_self_mul_conjTranspose X).nonneg)
    (Set.mem_Ici.mpr (posSemidef_self_mul_conjTranspose Y).nonneg)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) hn
  rw [hm, smul_eq_mul, smul_eq_mul] at h
  unfold moment
  linarith

/-- The two signs have identical row Gram matrices. Averaging their column
Gram matrices deletes the off-diagonal blocks. -/
private theorem power_gram_sum {q : ℝ} (hq : 1 ≤ q) (hq2 : q < 2) (X Y : Matrix d d ℂ) :
    power (q / 2) (X * Xᴴ + Y * Yᴴ) ≤ moment q X + moment q Y := by
  have h := moment_pair hq hq2 (fromBlocks X Y 0 (0 : Matrix d d ℂ))ᴴ
    (fromBlocks X (-Y) 0 (0 : Matrix d d ℂ))ᴴ (fromBlocks (Xᴴ * X) 0 0 (Yᴴ * Y)) (by
      simp only [conjTranspose_conjTranspose, fromBlocks_conjTranspose, conjTranspose_zero,
        conjTranspose_neg, fromBlocks_multiply, Matrix.mul_zero, add_zero,
        Matrix.mul_neg, Matrix.neg_mul, neg_neg, fromBlocks_add, add_neg_cancel])
  have hx : power (q / 2) (Xᴴ * X) = moment q X := by
    simpa only [moment, conjTranspose_conjTranspose] using moment_star q X
  have hy : power (q / 2) (Yᴴ * Y) = moment q Y := by
    simpa only [moment, conjTranspose_conjTranspose] using moment_star q Y
  rw [moment_block, moment_block, conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    power_diag _ (isHermitian_conjTranspose_mul_self X) (isHermitian_conjTranspose_mul_self Y),
    hx, hy] at h
  linarith [power_nonneg (q / 2) (0 : Matrix d d ℂ) le_rfl]

theorem moment_add {q : ℝ} (hq : 1 ≤ q) (hq2 : q < 2) (X Y : Matrix d d ℂ) :
    moment q (X + Y) ≤ (2 : ℝ) ^ q * (moment q X + moment q Y) := by
  have h := moment_pair hq hq2 (X + Y) (X - Y) (X * Xᴴ + Y * Yᴴ) (by
    simp only [conjTranspose_add, conjTranspose_sub, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_add, Matrix.mul_sub]
    abel)
  calc
    _ ≤ 2 * (moment q X + moment q Y) := by
      linarith [moment_nonneg q (X - Y), power_gram_sum hq hq2 X Y]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le (by norm_num) hq)
      (add_nonneg (moment_nonneg q X) (moment_nonneg q Y))

end Pisier.Transfer
