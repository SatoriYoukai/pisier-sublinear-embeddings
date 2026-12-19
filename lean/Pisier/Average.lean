import Pisier.Trajectory

/-! Average over the separate tests with equal weight for all layers. -/

noncomputable section
namespace Pisier

variable {ι ω m n : Type} [Fintype ι] [Fintype ω] [Fintype m] [Fintype n]
    [DecidableEq m] {b : ℕ} [NeZero (8 * b ^ 3)] {ε : ℝ}

def Layer.meanTrace (u : Layer ι ω b ε) (X : ι → Matrix m n ℂ) : ℝ :=
  (∑ p, nuclear (test u.S u.enumerate X p)) /
    ((Fintype.card (ω × ZMod (8 * b ^ 3)) : ℝ) * (Fintype.card m : ℝ))

theorem Layer.meanTrace_nonneg (u : Layer ι ω b ε) (X : ι → Matrix m n ℂ) :
    0 ≤ u.meanTrace X :=
  div_nonneg (Finset.sum_nonneg fun _ _ => nuclear_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

variable [Nonempty m] [DecidableEq n] {r : ℕ} {I : ℕ → Type}
    [∀ t, Fintype (I t)] [∀ t, Nonempty (I t)] [∀ t, DecidableEq (I t)]

def layerConstant (r b : ℕ) : ℝ :=
  Real.sqrt (parGamma r * fourthBound b (parEps r) (parGamma r) (parL r b))

theorem layerConstant_pos (r b : ℕ) : 0 < layerConstant r b := by
  have h := parGamma_pos r
  have he := parEps_pos r
  unfold layerConstant fourthBound
  positivity

/-- The raw layer average is taken before multiplying all row values by
the common scalar √(r+1). Each layer uses the same fixed test on every tuple. -/
theorem trajectory_average (hr : 0 < r) (hb : 0 < b) (hkb : Fintype.card (I 0) ≤ b ^ r)
    (A : ∀ t, t ≤ r → Layer (I t) (I (t + 1)) b (parEps r))
    (X : ∀ t, I t → Matrix m n ℂ)
    (hv : Variance (X 0) 1)
    (he : 1 / (((r : ℝ) + 1) * parGamma r) ≤ energy (X 0))
    (hf : ∀ t (ht : t < r), X (t + 1) = (A t ht.le).forward (X t)) :
    parSigma r ^ 4 / layerConstant r b / ((r : ℝ) + 1) ≤
      (∑ t : Fin (r + 1), (A t.val (Nat.le_of_lt_succ t.isLt)).meanTrace (X t.val)) /
        ((r : ℝ) + 1) := by
  obtain ⟨t, ht, hit⟩ := trajectory hr hb hkb A X hv he hf
  apply div_le_div_of_nonneg_right _ (by positivity)
  let f : Fin (r + 1) → ℝ := fun i => (A i.val (Nat.le_of_lt_succ i.isLt)).meanTrace (X i.val)
  let j : Fin (r + 1) := ⟨t, Nat.lt_succ_of_le ht⟩
  have hsingle : f j ≤ ∑ i, f i := Finset.single_le_sum (f := f)
    (fun i _ => Layer.meanTrace_nonneg _ _) (Finset.mem_univ j)
  refine le_trans ?_ hsingle
  change _ ≤ (A t ht).meanTrace (X t)
  rw [div_le_iff₀ (layerConstant_pos r b), Layer.meanTrace, div_mul_eq_mul_div,
    le_div_iff₀ (mul_pos (Nat.cast_pos.mpr Fintype.card_pos)
      (Nat.cast_pos.mpr Fintype.card_pos)), mul_comm (parSigma r ^ 4), mul_comm _ (layerConstant r b)]
  exact hit

end Pisier
