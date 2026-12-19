import Pisier.Basic

/-! Removing the constant mode of a regular incidence operator. -/

namespace Pisier

variable {ι ω : Type} [Fintype ι] [Fintype ω]

private theorem sum_sq_shift (g : ι → ℂ) (hg : (∑ i, g i) = 0) (c : ℂ) :
    (∑ i, ‖g i + c‖ ^ 2) = (∑ i, ‖g i‖ ^ 2) + (Fintype.card ι : ℝ) * ‖c‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_mul, hg, zero_mul,
    Complex.zero_re, mul_zero, add_zero]

/-- A bound for zero-sum inputs implies the scalar estimate used in `mix_cross`.
The first term is exactly the diagonal contribution, in counting measure. -/
theorem centered_mixing [Nonempty ι] (S : ω → Finset ι) {b d ε : ℝ}
    (hd : 0 ≤ d) (hε : 0 ≤ ε)
    (hrow : ∀ t, ((S t).card : ℝ) = b)
    (hcol : ∀ a : ι → ℝ, (∑ t, ∑ i : S t, a i) = d * ∑ i, a i)
    (hmix : ∀ g : ι → ℂ, (∑ i, g i) = 0 →
      (∑ t, ‖∑ i : S t, g i‖ ^ 2) ≤ d * (1 + ε) * (∑ i, ‖g i‖ ^ 2)) :
    ∀ f : ι → ℂ, (∑ t, ‖∑ i : S t, f i‖ ^ 2) ≤
      (∑ t, ∑ i : S t, ‖f i‖ ^ 2) + (d * ε) * (∑ i, ‖f i‖ ^ 2) +
        ((Fintype.card ω : ℝ) * b ^ 2 / (Fintype.card ι : ℝ) ^ 2) * ‖∑ i, f i‖ ^ 2 := by
  intro f
  let μ : ℂ := (∑ i, f i) / (Fintype.card ι : ℂ)
  let g : ι → ℂ := fun i => f i - μ
  have hn : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hg : (∑ i, g i) = 0 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, μ]
    rw [mul_div_cancel₀ _ hn, sub_self]
  have henergy : (∑ i, ‖g i‖ ^ 2) ≤ ∑ i, ‖f i‖ ^ 2 := by
    calc
      _ ≤ (∑ i, ‖g i‖ ^ 2) + (Fintype.card ι : ℝ) * ‖μ‖ ^ 2 :=
        le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      _ = _ := by rw [← sum_sq_shift g hg μ]; simp only [g, sub_add_cancel]
  have hout : (∑ t, ∑ i : S t, g i) = 0 := by
    apply Complex.ext
    · have hr := congrArg Complex.re hg
      rw [Complex.re_sum, Complex.zero_re] at hr
      simp only [Complex.re_sum, Complex.zero_re]
      rw [hcol (fun i => (g i).re), hr, mul_zero]
    · have hi := congrArg Complex.im hg
      rw [Complex.im_sum, Complex.zero_im] at hi
      simp only [Complex.im_sum, Complex.zero_im]
      rw [hcol (fun i => (g i).im), hi, mul_zero]
  have hsplit (t : ω) :
      (∑ i : S t, f i) = (∑ i : S t, g i) + (b : ℂ) * μ := by
    have hb : ((S t).card : ℂ) = (b : ℂ) := by rw [← hrow t, Complex.ofReal_natCast]
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul, hb, sub_add_cancel]
  have hmean : (Fintype.card ω : ℝ) * ‖(b : ℂ) * μ‖ ^ 2 =
      ((Fintype.card ω : ℝ) * b ^ 2 / (Fintype.card ι : ℝ) ^ 2) * ‖∑ i, f i‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp only [μ]
    rw [norm_div, Complex.norm_natCast, div_pow]
    ring
  simp only [hsplit]
  rw [sum_sq_shift (fun t => ∑ i : S t, g i) hout ((b : ℂ) * μ), hmean,
    hcol (fun i => ‖f i‖ ^ 2)]
  refine add_le_add ?_ le_rfl
  calc
    _ ≤ d * (1 + ε) * (∑ i, ‖g i‖ ^ 2) := hmix g hg
    _ ≤ d * (1 + ε) * (∑ i, ‖f i‖ ^ 2) :=
      mul_le_mul_of_nonneg_left henergy (mul_nonneg hd (add_nonneg zero_le_one hε))
    _ = _ := by ring

end Pisier
