import Pisier.Nuclear
import Mathlib.Algebra.QuadraticDiscriminant

/-! The local trace estimate from two Hilbert–Schmidt Cauchy–Schwarz bounds. -/

noncomputable section
namespace Pisier
open Matrix
open scoped Matrix

variable {ω m n : Type} [Fintype ω] [Fintype m] [Fintype n]

private theorem holder_quad (X Y : Matrix m n ℂ) (r : ℝ) :
    0 ≤ hs Y * (r * r) + 2 * (X * Yᴴ).trace.re * r + hs X := by
  have hsym : (Y * Xᴴ).trace.re = (X * Yᴴ).trace.re := by
    have h := trace_conjTranspose (X * Yᴴ)
    rw [conjTranspose_mul, conjTranspose_conjTranspose] at h
    rw [h, Complex.star_def, Complex.conj_re]
  refine (hs_nonneg (X + r • Y)).trans (le_of_eq ?_)
  simp only [hs, conjTranspose_add, conjTranspose_smul, star_trivial,
    Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
    trace_add, trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul, hsym]
  ring

/-- Cauchy–Schwarz for the real trace pairing of rectangular matrix families. -/
theorem hs_cauchy_sum (X Y : ω → Matrix m n ℂ) :
    (∑ t, (X t * (Y t)ᴴ).trace.re) ^ 2 ≤ (∑ t, hs (Y t)) * (∑ t, hs (X t)) := by
  have hquad (r : ℝ) : 0 ≤ (∑ t, hs (Y t)) * (r * r) +
      (2 * ∑ t, (X t * (Y t)ᴴ).trace.re) * r + ∑ t, hs (X t) := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_nonneg fun t _ => holder_quad (X t) (Y t) r
  have h := discrim_le_zero hquad
  rw [discrim] at h
  linarith only [h]

private theorem holder_pair (Y : Matrix m n ℂ) (B : Matrix n m ℂ) :
    ((Yᴴ * Y) * (B * Bᴴ)ᴴ).trace.re = hs (Y * B) := by
  rw [(isHermitian_mul_conjTranspose_self B).eq, hs, conjTranspose_mul,
    trace_mul_cycle' (Y * B) Bᴴ Yᴴ]
  simp only [Matrix.mul_assoc]

private theorem holder_gram (Y : Matrix m n ℂ) : hs (Yᴴ * Y) = hs (Y * Yᴴ) := by
  simp only [hs, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [← Matrix.mul_assoc, trace_mul_comm _ Y]
  simp only [Matrix.mul_assoc]

private theorem holder_combine {x a b c d : ℝ} (h₁ : x ^ 2 ≤ a * b) (h₂ : b ^ 2 ≤ c * d) :
    x ^ 4 ≤ a ^ 2 * c * d := by
  calc
    x ^ 4 = (x ^ 2) ^ 2 := by ring
    _ ≤ (a * b) ^ 2 := pow_le_pow_left₀ (sq_nonneg x) h₁ 2
    _ = a ^ 2 * b ^ 2 := mul_pow a b 2
    _ ≤ a ^ 2 * (c * d) := mul_le_mul_of_nonneg_left h₂ (sq_nonneg a)
    _ = _ := (mul_assoc _ _ _).symm

/-- Factor X = ABᴴ. Pair YB with A, then pair YᴴY with BBᴴ.
All sums and traces are unnormalized, and no division by an energy is needed. -/
theorem holder_trace [DecidableEq m] [DecidableEq n] (X Y : ω → Matrix m n ℂ) :
    (∑ t, (Y t * (X t)ᴴ).trace.re) ^ 4 ≤
      (∑ t, nuclear (X t)) ^ 2 * (∑ t, hs (X t)) * (∑ t, hs (Y t * (Y t)ᴴ)) := by
  obtain ⟨A, hA⟩ := Classical.axiomOfChoice (fun t => nuclear_factors (X t))
  obtain ⟨B, hB⟩ := Classical.axiomOfChoice hA
  have hprod (t : ω) : (Y t * B t) * (A t)ᴴ = Y t * (X t)ᴴ := by
    rw [(hB t).1, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hn (t : ω) : hs (A t) = nuclear (X t) := (hB t).2.1
  have hb (t : ω) : hs (B t * (B t)ᴴ) = hs (X t) := (hB t).2.2
  refine holder_combine (b := ∑ t, hs (Y t * B t)) ?_ ?_
  · simpa only [hprod, hn] using hs_cauchy_sum (fun t => Y t * B t) A
  · simpa only [holder_pair, hb, holder_gram] using
      hs_cauchy_sum (fun t => (Y t)ᴴ * Y t) (fun t => B t * (B t)ᴴ)

end Pisier
