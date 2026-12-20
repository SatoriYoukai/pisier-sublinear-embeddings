import Frame.Basic

/-! Uniform replication gives the same sample mass to each layer. -/

namespace Pisier

variable {I : ℕ → Type} [∀ t, Fintype (I t)] {r C : ℕ}

private theorem replicated_size (b : ℕ) [NeZero (8 * b ^ 3)]
    (hI : ∀ t, t ≤ r + 1 → Fintype.card (I t) = Fintype.card (I 0) * C ^ t)
    (t : Fin (r + 1)) :
    Fintype.card (I (t.val + 1) × ZMod (8 * b ^ 3)) * C ^ (r - t.val) =
      8 * b ^ 3 * (Fintype.card (I 0) * C ^ (r + 1)) := by
  have ht : t.val ≤ r := Nat.le_of_lt_succ t.isLt
  rw [Fintype.card_prod, ZMod.card, hI _ (Nat.succ_le_succ ht)]
  calc
    _ = 8 * b ^ 3 * (Fintype.card (I 0) * (C ^ (r - t.val) * C ^ (t.val + 1))) := by
      ac_rfl
    _ = _ := by rw [← pow_add, ← Nat.add_assoc, Nat.sub_add_cancel ht]

/-- Giving each observation exactly N copies preserves its contribution to the mean. -/
private theorem replicated_mean {α : Type} [Fintype α] {N : ℕ} (hN : 0 < N)
    (f : α → ℝ) :
    (∑ p : α × Fin N, f p.1) / ((Fintype.card α * N : ℕ) : ℝ) =
      (∑ i, f i) / (Fintype.card α : ℝ) := by
  rw [Fintype.sum_prod_type_right]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.cast_mul, mul_comm (Fintype.card α : ℝ)]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hN.ne')

/-- All r+1 replicated layers have the size of the final layer. -/
theorem samples_card [∀ t, Nonempty (I t)] (b : ℕ) [NeZero (8 * b ^ 3)]
    (_hC : 0 < C)
    (hI : ∀ t, t ≤ r + 1 → Fintype.card (I t) = Fintype.card (I 0) * C ^ t) :
    Fintype.card (Samples I r b C) = sampleCount (Fintype.card (I 0)) r b C := by
  -- The counting identity itself does not use positivity of the replication factor.
  have h (t : Fin (r + 1)) :
      Fintype.card ((I (t.val + 1) × ZMod (8 * b ^ 3)) × Fin (C ^ (r - t.val))) =
        8 * b ^ 3 * (Fintype.card (I 0) * C ^ (r + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact replicated_size b hI t
  unfold Samples sampleCount
  rw [Fintype.card_sigma]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  ac_rfl

/-- Uniform averaging over the stack is equal to averaging the layer means. -/
theorem samples_mean [∀ t, Nonempty (I t)] {b : ℕ} [NeZero (8 * b ^ 3)]
    (hC : 0 < C)
    (hI : ∀ t, t ≤ r + 1 → Fintype.card (I t) = Fintype.card (I 0) * C ^ t)
    (f : ∀ t : Fin (r + 1), I (t.val + 1) × ZMod (8 * b ^ 3) → ℝ) :
    (∑ p : Samples I r b C, f p.1 p.2.1) / (Fintype.card (Samples I r b C) : ℝ) =
      (∑ t : Fin (r + 1), (∑ j, f t j) /
        (Fintype.card (I (t.val + 1) × ZMod (8 * b ^ 3)) : ℝ)) / ((r : ℝ) + 1) := by
  have hc : Fintype.card (Samples I r b C) =
      8 * b ^ 3 * (Fintype.card (I 0) * C ^ (r + 1)) * (r + 1) := by
    rw [samples_card b hC hI, sampleCount]
    ac_rfl
  rw [hc, Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← div_div]
  refine congrArg (fun x : ℝ => x / ((r : ℝ) + 1)) ?_
  unfold Samples
  rw [Fintype.sum_sigma, Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← replicated_size b hI t]
  exact replicated_mean (pow_pos hC (r - t.val)) (f t)

end Pisier
