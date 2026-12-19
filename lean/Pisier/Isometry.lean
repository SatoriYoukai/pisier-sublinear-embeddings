import Pisier.Test

/-! The local test preserves the mean real Hilbert--Schmidt pairing. -/

namespace Pisier
open scoped Matrix

variable {ι ω m n : Type} [Fintype m] [Fintype n]

private theorem mixed_trace {α : Type} [Fintype α] (X Y : α → Matrix m n ℂ) (u : α → ℂ) :
    ((∑ i, u i • Y i) * (∑ j, u j • X j)ᴴ).trace.re =
      ∑ i, ∑ j, ((u i * star (u j)) * (Y i * (X j)ᴴ).trace).re := by
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
  simp only [Matrix.mul_sum, Matrix.conjTranspose_smul]
  simp only [Matrix.smul_mul]
  simp only [Matrix.mul_smul, smul_smul]
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Complex.re_sum]

private theorem scaled_trace (b : ℕ) (X Y : Matrix m n ℂ) :
    (((Real.sqrt (b : ℝ))⁻¹ • Y) * ((Real.sqrt (b : ℝ))⁻¹ • X)ᴴ).trace.re =
      (b : ℝ)⁻¹ * (Y * Xᴴ).trace.re := by
  rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg b),
    Matrix.trace_smul, Complex.smul_re, smul_eq_mul]

private theorem second_expansion {b : ℕ} [NeZero (8 * b ^ 3)] (hb : 0 < b)
    (X Y : Fin b → Matrix m n ℂ) :
    (∑ z : ZMod (8 * b ^ 3),
      ((∑ i, phase z i • Y i) * (∑ j, phase z j • X j)ᴴ).trace.re) =
    (Fintype.card (ZMod (8 * b ^ 3)) : ℝ) * ∑ i, (Y i * (X i)ᴴ).trace.re := by
  have h (i j : Fin b) :
      (∑ z, ((phase z i * star (phase z j)) * (Y i * (X j)ᴴ).trace).re) =
      if i = j then (Fintype.card (ZMod (8 * b ^ 3)) : ℝ) * (Y i * (X j)ᴴ).trace.re
      else 0 := by
    rw [← Complex.re_sum, ← Finset.sum_mul, phase_two hb]
    by_cases hij : i = j
    · rw [if_pos hij, if_pos hij, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    · rw [if_neg hij, if_neg hij, zero_mul, Complex.zero_re]
  simp only [mixed_trace]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [h, Fintype.sum_ite_eq]

/-- Orthogonality within each row and regularity across rows give the exact
mean pairing identity, written without dividing by either cardinality. -/
theorem test_isometry [Fintype ι] [Fintype ω] [Nonempty ι] [DecidableEq ι]
    {b : ℕ} [NeZero (8 * b ^ 3)] {d ε : ℝ}
    (S : ω → Finset ι) (e : ∀ t, Fin b ≃ ↥(S t)) (s : Incidence S (b : ℝ) d ε)
    (X Y : ι → Matrix m n ℂ) :
    (Fintype.card ι : ℝ) * (∑ p, (test S e Y p * (test S e X p)ᴴ).trace.re) =
    (Fintype.card (ω × ZMod (8 * b ^ 3)) : ℝ) * (∑ i, (Y i * (X i)ᴴ).trace.re) := by
  have hb : 0 < b := Nat.cast_pos.mp s.row_pos
  have row (t : ω) :
      (∑ z, (test S e Y (t, z) * (test S e X (t, z))ᴴ).trace.re) =
      (b : ℝ)⁻¹ * ((Fintype.card (ZMod (8 * b ^ 3)) : ℝ) *
        ∑ i : S t, (Y i * (X i)ᴴ).trace.re) := by
    simp only [test, scaled_trace]
    rw [← Finset.mul_sum, second_expansion hb (fun i => X (e t i)) (fun i => Y (e t i))]
    rw [(e t).sum_comp (fun i : S t => (Y i * (X i)ᴴ).trace.re)]
  rw [Fintype.sum_prod_type]
  simp only [row]
  rw [← Finset.mul_sum, ← Finset.mul_sum, s.regular (fun i => (Y i * (X i)ᴴ).trace.re),
    Fintype.card_prod, Nat.cast_mul]
  calc
    _ = (d * (Fintype.card ι : ℝ)) * (b : ℝ)⁻¹ *
        (Fintype.card (ZMod (8 * b ^ 3)) : ℝ) * (∑ i, (Y i * (X i)ᴴ).trace.re) := by ring
    _ = _ := by
      rw [s.count, mul_assoc (Fintype.card ω : ℝ) (b : ℝ), mul_inv_cancel₀ s.row_pos.ne',
        mul_one]

end Pisier
