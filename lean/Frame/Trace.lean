import Frame.Weights

/-! A single normalized trace estimate on the replicated row set. -/

noncomputable section
namespace Pisier
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]

/-- Positive real homogeneity, including the zero scalar. -/
theorem nuclear_real_smul (c : ℝ) (hc : 0 ≤ c) (X : Matrix m n ℂ) :
    nuclear (c • X) = c * nuclear X := by
  have h : CFC.sqrt ((c • X) * (c • X)ᴴ) = c • CFC.sqrt (X * Xᴴ) := by
    refine CFC.sqrt_unique ?_ ((CFC.sqrt_nonneg (X * Xᴴ)).posSemidef.smul hc).nonneg
    simp only [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
      CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose X).nonneg]
  rw [nuclear_eq_trace_sqrt, h, trace_smul, Complex.smul_re, smul_eq_mul,
    nuclear_eq_trace_sqrt]

private theorem stack_scale (x : ℝ) {a : ℝ} (ha : 0 < a) :
    x / Real.sqrt a = Real.sqrt a * (x / a) := by
  rw [div_eq_iff (Real.sqrt_pos.mpr ha).ne', mul_right_comm, Real.mul_self_sqrt ha.le,
    mul_div_cancel₀ _ ha.ne']

variable [Nonempty m] {I : ℕ → Type} [∀ t, Fintype (I t)] [∀ t, Nonempty (I t)]
    {r b C : ℕ} [NeZero (8 * b ^ 3)]

-- Each layer mean has a trace normalization by the row dimension. Undo it
-- once, after averaging the layer means with equal weights.
private theorem stack_mean {ε : ℝ} (A : Layers I r b ε) (hC : 0 < C)
    (hI : ∀ t, t ≤ r + 1 → Fintype.card (I t) = Fintype.card (I 0) * C ^ t)
    (X : I 0 → Matrix m n ℂ) :
    (∑ p, nuclear (stacked A C X p)) / (Fintype.card (Samples I r b C) : ℝ) =
      (∑ t : Fin (r + 1),
        (A t.val (Nat.le_of_lt_succ t.isLt)).meanTrace (evolve A X t.val)) /
        ((r : ℝ) + 1) * (Fintype.card m : ℝ) := by
  let u (t : Fin (r + 1)) := A t.val (Nat.le_of_lt_succ t.isLt)
  let f : ∀ t : Fin (r + 1), I (t.val + 1) × ZMod (8 * b ^ 3) → ℝ :=
    fun t j => nuclear (test (u t).S (u t).enumerate (evolve A X t.val) j)
  have hm : 0 < (Fintype.card m : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine (samples_mean (I := I) (r := r) (b := b) hC hI f).trans ?_
  rw [div_mul_eq_mul_div, Finset.sum_mul]
  refine congrArg (fun a : ℝ => a / ((r : ℝ) + 1)) ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [f, u, Layer.meanTrace, div_mul_eq_div_div, div_mul_cancel₀ _ hm.ne']

variable [DecidableEq n] [∀ t, DecidableEq (I t)]

/-- The uniform average over all replicated rows, after the common scaling
by √(r+1). This estimate holds simultaneously for all rectangular sizes. -/
theorem stacked_trace (A : Layers I r b (parEps r)) (hr : 0 < r) (hb : 0 < b)
    (hkb : Fintype.card (I 0) ≤ b ^ r) (hC : 0 < C)
    (hI : ∀ t, t ≤ r + 1 → Fintype.card (I t) = Fintype.card (I 0) * C ^ t)
    (X : I 0 → Matrix m n ℂ) (hv : Variance X 1)
    (he : 1 / (((r : ℝ) + 1) * parGamma r) ≤ energy X) :
    parSigma r ^ 4 / (Real.sqrt ((r : ℝ) + 1) * layerConstant r b) *
        (Fintype.card m : ℝ) ≤
      (∑ p, nuclear (Real.sqrt ((r : ℝ) + 1) • stacked A C X p)) /
        (Fintype.card (Samples I r b C) : ℝ) := by
  have h := trajectory_average (I := I) hr hb hkb A (evolve A X) hv he (evolve_succ A X)
  have ha : 0 < (r : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (Fintype.card m)))
    (Real.sqrt_nonneg ((r : ℝ) + 1))
  rw [← stack_mean A hC hI X] at hh
  rw [div_mul_eq_div_div_swap, stack_scale _ ha, mul_assoc]
  simpa only [nuclear_real_smul _ (Real.sqrt_nonneg ((r : ℝ) + 1)),
    ← Finset.mul_sum, mul_div_assoc] using hh

end Pisier
