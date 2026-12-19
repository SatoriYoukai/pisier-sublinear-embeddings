import Pisier.Basic

/-! Unnormalized energy bounds for the local fourth-moment test. -/

noncomputable section
namespace Pisier
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {ι m n : Type} [Fintype ι] [Fintype m] [Fintype n]

-- Compress the upper bound by a factor of the positive matrix itself.
private theorem small_hs_trace [DecidableEq m] {S : Matrix m m ℂ} {G : ℝ}
    (hS : 0 ≤ S) (h : S ≤ G • (1 : Matrix m m ℂ)) :
    hs S ≤ G * S.trace.re := by
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix m m ℂ, S = Yᴴ * Y :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS
  have hp := (Complex.nonneg_iff.mp
    (((Matrix.le_iff.mp h).mul_mul_conjTranspose_same Y).trace_nonneg)).1
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    trace_sub, trace_smul, trace_mul_cycle Y S Yᴴ, trace_mul_comm Y Yᴴ, ← hY,
    Complex.sub_re, Complex.smul_re, smul_eq_mul] at hp
  rw [hs, hS.posSemidef.isHermitian.eq]
  exact sub_nonneg.mp hp

private theorem small_gram_eq (Y : Matrix m n ℂ) : hs (Yᴴ * Y) = hs (Y * Yᴴ) := by
  simp only [hs, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [← Matrix.mul_assoc, trace_mul_comm _ Y]
  simp only [Matrix.mul_assoc]

/-- Both fourth moments and both squared norms of the Gram sums are bounded
using the row dimension, regardless of the number of columns. -/
theorem small_energy [DecidableEq m] [DecidableEq n]
    (Y : ι → Matrix m n ℂ) (L G : ℝ) (hG : 0 ≤ G)
    (hsmall : ∀ i, Y i * (Y i)ᴴ ≤ (L ^ 2) • (1 : Matrix m m ℂ))
    (hleft : (∑ i, Y i * (Y i)ᴴ) ≤ G • (1 : Matrix m m ℂ))
    (hright : (∑ i, (Y i)ᴴ * Y i) ≤ G • (1 : Matrix n n ℂ)) :
    (∑ i, hs (Y i * (Y i)ᴴ)) ≤ L ^ 2 * G * (Fintype.card m : ℝ) ∧
    (∑ i, hs ((Y i)ᴴ * Y i)) ≤ L ^ 2 * G * (Fintype.card m : ℝ) ∧
    hs (∑ i, Y i * (Y i)ᴴ) ≤ G ^ 2 * (Fintype.card m : ℝ) ∧
    hs (∑ i, (Y i)ᴴ * Y i) ≤ G ^ 2 * (Fintype.card m : ℝ) := by
  have htr : (∑ i, Y i * (Y i)ᴴ).trace.re ≤ G * (Fintype.card m : ℝ) := by
    have ht := (Matrix.le_iff.mp hleft).trace_nonneg
    rw [trace_sub, sub_nonneg, trace_smul, trace_one] at ht
    simpa only [Complex.smul_re, smul_eq_mul, Complex.natCast_re] using (Complex.le_def.mp ht).1
  have htr' : (∑ i, (Y i)ᴴ * Y i).trace.re ≤ G * (Fintype.card m : ℝ) := by
    have he : (∑ i, (Y i)ᴴ * Y i).trace = (∑ i, Y i * (Y i)ᴴ).trace := by
      rw [trace_sum, trace_sum]
      exact Finset.sum_congr rfl fun i _ => trace_mul_comm (Y i)ᴴ (Y i)
    rw [he]
    exact htr
  have hfour : (∑ i, hs (Y i * (Y i)ᴴ)) ≤ L ^ 2 * G * (Fintype.card m : ℝ) := by
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left htr (sq_nonneg L))
    rw [trace_sum, Complex.re_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      small_hs_trace (posSemidef_self_mul_conjTranspose (Y i)).nonneg (hsmall i)
  refine ⟨hfour, ?_, ?_, ?_⟩
  · simpa only [small_gram_eq] using hfour
  · rw [sq, mul_assoc]
    refine (small_hs_trace ?_ hleft).trans (mul_le_mul_of_nonneg_left htr hG)
    exact Finset.sum_nonneg fun i _ => (posSemidef_self_mul_conjTranspose (Y i)).nonneg
  · rw [sq, mul_assoc]
    refine (small_hs_trace ?_ hright).trans (mul_le_mul_of_nonneg_left htr' hG)
    exact Finset.sum_nonneg fun i _ => (posSemidef_conjTranspose_mul_self (Y i)).nonneg

end Pisier
