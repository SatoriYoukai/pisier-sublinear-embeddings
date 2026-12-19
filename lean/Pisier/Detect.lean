import Pisier.Step
import Pisier.Isometry
import Pisier.Fourth
import Pisier.Holder

/-! Detecting the energy of a small-singular-value component by the local trace test. -/

noncomputable section
namespace Pisier
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

private theorem detection_scalar {M ρ Γ J a c f u : ℝ}
    (hM : 0 ≤ M) (hρ : 0 ≤ ρ) (hΓ : 0 ≤ Γ) (hJ : 0 ≤ J)
    (hu : 0 ≤ u) (hf : 0 ≤ f) (ha : M * ρ ≤ a) (hc : c ≤ M * Γ)
    (hfour : f ≤ M * J) (hh : a ^ 4 ≤ u ^ 2 * c * f) :
    M * ρ ^ 2 ≤ Real.sqrt (Γ * J) * u := by
  have hright := mul_nonneg (Real.sqrt_nonneg (Γ * J)) hu
  rcases hM.eq_or_lt with hM | hM
  · rw [← hM, zero_mul]
    exact hright
  have h : (M * ρ) ^ 4 ≤ u ^ 2 * (M * Γ) * (M * J) := by
    refine (pow_le_pow_left₀ (mul_nonneg hM.le hρ) ha 4).trans (hh.trans ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hc (sq_nonneg _)) hfour hf
      (mul_nonneg (sq_nonneg _) (mul_nonneg hM.le hΓ))
  apply (sq_le_sq₀ (mul_nonneg hM.le (sq_nonneg _)) hright).mp
  apply le_of_mul_le_mul_left _ (pow_pos hM 2)
  rw [mul_pow (Real.sqrt _) u, Real.sq_sqrt (mul_nonneg hΓ hJ)]
  linarith only [h]

variable {ι ω m n : Type} [Fintype ι] [Fintype ω] [Fintype m] [Fintype n]
    [Nonempty ι] [DecidableEq ι] [DecidableEq m] [DecidableEq n]

omit [Nonempty ι] [DecidableEq ι] in
theorem Variance.energy {X : ι → Matrix m n ℂ} {Γ : ℝ} (h : Variance X Γ) :
    (∑ i, hs (X i)) ≤ (Fintype.card ι : ℝ) * (Fintype.card m : ℝ) * Γ := by
  have ht := (Matrix.le_iff.mp h.left).trace_nonneg
  rw [trace_sub, sub_nonneg, trace_smul, trace_one] at ht
  rw [mul_right_comm]
  simpa only [hs, trace_sum, Complex.re_sum, Complex.smul_re, smul_eq_mul,
    Complex.natCast_re] using (Complex.le_def.mp ht).1

/-- The component Y need not be specified by singular vectors. Its two variance
bounds, pointwise upper cutoff, and the pairing inequality suffice. In particular
the test is fixed in advance and only X is fed to the nuclear norm. -/
theorem detect_small {b : ℕ} [NeZero (8 * b ^ 3)] {d ε Γ L ρ : ℝ}
    (S : ω → Finset ι) (e : ∀ t, Fin b ≃ ↥(S t)) (s : Incidence S (b : ℝ) d ε)
    (X Y : ι → Matrix m n ℂ) (hΓ : 0 ≤ Γ) (hρ : 0 ≤ ρ)
    (hx : Variance X Γ) (hy : Variance Y Γ)
    (hsmall : ∀ i, Y i * (Y i)ᴴ ≤ (L ^ 2) • (1 : Matrix m m ℂ))
    (hpair : ∀ i, hs (Y i) ≤ (Y i * (X i)ᴴ).trace.re)
    (he : (Fintype.card ι : ℝ) * (Fintype.card m : ℝ) * ρ ≤ ∑ i, hs (Y i)) :
    (Fintype.card (ω × ZMod (8 * b ^ 3)) : ℝ) * (Fintype.card m : ℝ) * ρ ^ 2 ≤
      Real.sqrt (Γ * (2 * (Γ ^ 2 + (1 + ε) * L ^ 2 * Γ / (b : ℝ)))) *
        ∑ p, nuclear (test S e X p) := by
  have hN : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hP : 0 ≤ (Fintype.card (ω × ZMod (8 * b ^ 3)) : ℝ) := Nat.cast_nonneg _
  refine detection_scalar (mul_nonneg hP (Nat.cast_nonneg _)) hρ hΓ ?_
    (Finset.sum_nonneg fun _ _ => nuclear_nonneg _)
    (Finset.sum_nonneg fun _ _ => hs_nonneg _) ?_ ?_
    (fourth_test S e s Y hΓ hsmall hy.left hy.right)
    (holder_trace (test S e X) (test S e Y))
  · exact mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _)
      (div_nonneg (mul_nonneg (mul_nonneg (add_nonneg zero_le_one s.error_nonneg)
        (sq_nonneg _)) hΓ) s.row_pos.le))
  · apply le_of_mul_le_mul_left _ hN
    rw [test_isometry S e s X Y]
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left (he.trans (Finset.sum_le_sum fun i _ => hpair i)) hP)
  · apply le_of_mul_le_mul_left _ hN
    unfold hs
    rw [test_isometry S e s X X]
    exact (mul_le_mul_of_nonneg_left hx.energy hP).trans_eq (by ring)

end Pisier
