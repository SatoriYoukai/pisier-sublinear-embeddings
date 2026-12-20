import Frame.Basic

/-! The initial scalar change of coordinates preserves the two variance bounds
and supplies the energy required by the trajectory estimate. -/

noncomputable section
namespace Pisier
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {ι m n : Type}

private theorem input_transpose_le {A B : Matrix m m ℂ} (h : A ≤ B) : Aᵀ ≤ Bᵀ := by
  rw [Matrix.le_iff, ← Matrix.transpose_sub]
  exact (Matrix.le_iff.mp h).transpose

-- Collect the same row of every matrix into a scalar matrix with tuple index ι.
private def inputRows (Y : ι → Matrix m n ℂ) (p : m) : Matrix ι n ℂ :=
  Matrix.of fun i j => Y i p j

variable [Fintype ι]

private theorem inputRows_act (T : Matrix ι ι ℂ) (Y : ι → Matrix m n ℂ) (p : m) :
    inputRows (act T Y) p = T * inputRows Y p := by
  ext i j
  simp only [inputRows, Matrix.of_apply, act, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply]

private theorem inputRows_gram [Fintype m] (Y : ι → Matrix m n ℂ) :
    (∑ i, (Y i)ᴴ * Y i) = ∑ p, (inputRows Y p)ᴴ * inputRows Y p := by
  ext j k
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, inputRows,
    Matrix.of_apply]
  rw [Finset.sum_comm]

variable [Fintype m] [Fintype n] [DecidableEq ι]

private theorem input_compress (T : Matrix ι ι ℂ) (V : Matrix ι n ℂ) {l u : ℝ}
    (hl : l • (1 : Matrix ι ι ℂ) ≤ Tᴴ * T)
    (hu : Tᴴ * T ≤ u • (1 : Matrix ι ι ℂ)) :
    l • (Vᴴ * V) ≤ (T * V)ᴴ * (T * V) ∧ (T * V)ᴴ * (T * V) ≤ u • (Vᴴ * V) := by
  have hl' := (Matrix.le_iff.mp hl).conjTranspose_mul_mul_same V
  have hu' := (Matrix.le_iff.mp hu).conjTranspose_mul_mul_same V
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_assoc] at hl' hu'
  simp only [Matrix.le_iff, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  exact ⟨hl', hu'⟩

private theorem input_gram_bounds (T : Matrix ι ι ℂ) (Y : ι → Matrix m n ℂ) {l u : ℝ}
    (hl : l • (1 : Matrix ι ι ℂ) ≤ Tᴴ * T)
    (hu : Tᴴ * T ≤ u • (1 : Matrix ι ι ℂ)) :
    l • (∑ i, (Y i)ᴴ * Y i) ≤ (∑ i, (act T Y i)ᴴ * act T Y i) ∧
    (∑ i, (act T Y i)ᴴ * act T Y i) ≤ u • (∑ i, (Y i)ᴴ * Y i) := by
  simp only [inputRows_gram Y, inputRows_gram (act T Y), inputRows_act, Finset.smul_sum]
  exact ⟨Finset.sum_le_sum fun p _ => (input_compress T (inputRows Y p) hl hu).1,
    Finset.sum_le_sum fun p _ => (input_compress T (inputRows Y p) hl hu).2⟩

/-- Transfer scalar frame bounds to rectangular tuples. Transposition commutes
with the scalar action, so the same coefficients control both Gram sums. -/
theorem initial_bounds [Nonempty ι] [Nonempty m] [DecidableEq m] [DecidableEq n]
    (T : Matrix ι ι ℂ) (Y : ι → Matrix m n ℂ) (a : ℝ) (ha : 0 ≤ a)
    (hl : ((Fintype.card ι : ℝ) * a) • (1 : Matrix ι ι ℂ) ≤ Tᴴ * T)
    (hu : Tᴴ * T ≤ (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℂ))
    (hy : (∑ i, Y i * (Y i)ᴴ) = (1 : Matrix m m ℂ))
    (hz : (∑ i, (Y i)ᴴ * Y i) ≤ (1 : Matrix n n ℂ)) :
    Variance (act T Y) 1 ∧ a ≤ energy (act T Y) := by
  have hr := (input_gram_bounds T Y hl hu).2
  have ht (j : ι) : act T (fun i => (Y i)ᵀ) j = (act T Y j)ᵀ := by
    simp only [act, Matrix.transpose_sum, Matrix.transpose_smul]
  obtain ⟨hlo, hhi⟩ := input_gram_bounds T (fun i => (Y i)ᵀ) hl hu
  have hL := input_transpose_le hlo
  have hU := input_transpose_le hhi
  simp only [ht, Matrix.transpose_smul, Matrix.transpose_sum, Matrix.transpose_mul,
    Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, Matrix.transpose_transpose,
    hy] at hL hU
  constructor
  · constructor
    · simpa only [mul_one] using hU
    · rw [mul_one]
      refine hr.trans ?_
      simp only [Nat.cast_smul_eq_nsmul ℝ]
      exact nsmul_le_nsmul_right hz _
  · rcases ha.eq_or_lt with hzero | hpos
    · rw [← hzero]
      exact energy_nonneg _
    have htr := (Matrix.le_iff.mp hL).trace_nonneg
    rw [Matrix.trace_sub, sub_nonneg, Matrix.trace_smul, Matrix.trace_one] at htr
    rw [energy, le_div_iff₀ (mul_pos (Nat.cast_pos.mpr Fintype.card_pos)
      (Nat.cast_pos.mpr Fintype.card_pos)), ← mul_assoc, mul_comm a]
    simpa only [hs, Matrix.trace_sum, Complex.re_sum, Complex.smul_re, smul_eq_mul,
      Complex.natCast_re] using (Complex.le_def.mp htr).1

end Pisier
