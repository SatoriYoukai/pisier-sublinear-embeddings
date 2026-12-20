import Frame.Weights

/-! The uniform stack has the average energy of the evolved inputs. -/

namespace Pisier

variable {m n : Type} [Fintype m] [Fintype n]

private theorem local_test_energy {ι ω : Type} [Fintype ι] [Fintype ω]
    [Nonempty ι] [Nonempty ω] [DecidableEq ι] {b : ℕ} [NeZero (8 * b ^ 3)] {ε : ℝ}
    (u : Layer ι ω b ε) (X : ι → Matrix m n ℂ) :
    energy (test u.S u.enumerate X) = energy X := by
  unfold energy
  rw [← div_div, ← div_div]
  refine congrArg (fun z : ℝ => z / (Fintype.card m : ℝ)) ?_
  have hi : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ho : (Fintype.card (ω × ZMod (8 * b ^ 3)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply (div_eq_div_iff ho hi).mpr
  rw [mul_comm _ (Fintype.card ι : ℝ), mul_comm _ (Fintype.card (ω × ZMod (8 * b ^ 3)) : ℝ)]
  exact test_isometry u.S u.enumerate u.inc X X

variable {I : ℕ → Type} [∀ t, Fintype (I t)] {r b C : ℕ} {ε : ℝ}

private theorem evolve_upper (A : Layers I r b ε) (X : I 0 → Matrix m n ℂ) :
    ∀ t, t ≤ r → energy (evolve A X t) ≤ (2 : ℝ) ^ t * energy X := by
  intro t
  induction t with
  | zero =>
    intro _
    simp only [evolve_zero, pow_zero, one_mul, le_refl]
  | succ t ih =>
    intro ht
    have h : t < r := ht
    rw [evolve_succ A X t h, pow_succ', mul_assoc]
    exact ((A t h.le).bound.upper_energy (evolve A X t)).trans
      (mul_le_mul_of_nonneg_left (ih h.le) (by norm_num))

variable [∀ t, Nonempty (I t)] [∀ t, DecidableEq (I t)] [NeZero (8 * b ^ 3)]

/-- The row multiplicities make the layer weights equal. The tests themselves
preserve normalized energy, with the same row dimension at every layer. -/
theorem stacked_energy_eq (A : Layers I r b ε) (hC : 0 < C)
    (hI : ∀ t, t ≤ r + 1 → Fintype.card (I t) = Fintype.card (I 0) * C ^ t)
    (X : I 0 → Matrix m n ℂ) :
    energy (stacked A C X) =
      (∑ t : Fin (r + 1), energy (evolve A X t.val)) / ((r : ℝ) + 1) := by
  let F : ∀ t : Fin (r + 1), I (t.val + 1) × ZMod (8 * b ^ 3) → Matrix m n ℂ :=
    fun t =>
      let u := A t.val (Nat.le_of_lt_succ t.isLt)
      test u.S u.enumerate (evolve A X t.val)
  have h := samples_mean (I := I) (r := r) (b := b) hC hI (fun t j => hs (F t j))
  calc
    energy (stacked A C X) =
        ((∑ p : Samples I r b C, hs (F p.1 p.2.1)) / (Fintype.card (Samples I r b C) : ℝ)) /
          (Fintype.card m : ℝ) := (div_div _ _ _).symm
    _ = _ := by
      rw [h, div_right_comm _ ((r : ℝ) + 1) (Fintype.card m : ℝ), Finset.sum_div]
      refine congrArg (fun z : ℝ => z / ((r : ℝ) + 1)) ?_
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [div_div]
      exact local_test_energy (A t.val (Nat.le_of_lt_succ t.isLt)) (evolve A X t.val)

/-- The initial layer gives the lower bound, and the Bessel estimates control
every layer above by the same factor 2^r. -/
theorem stacked_energy (A : Layers I r b ε) (hC : 0 < C)
    (hI : ∀ t, t ≤ r + 1 → Fintype.card (I t) = Fintype.card (I 0) * C ^ t)
    (X : I 0 → Matrix m n ℂ) :
    energy X / ((r : ℝ) + 1) ≤ energy (stacked A C X) ∧
      energy (stacked A C X) ≤ parGamma r * energy X := by
  rw [stacked_energy_eq A hC hI X]
  constructor
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact Finset.single_le_sum (f := fun t : Fin (r + 1) => energy (evolve A X t.val))
      (fun _ _ => energy_nonneg _) (Finset.mem_univ (0 : Fin (r + 1)))
  · rw [div_le_iff₀ (by positivity : 0 < (r : ℝ) + 1)]
    calc
      _ ≤ ∑ _t : Fin (r + 1), parGamma r * energy X := by
        refine Finset.sum_le_sum fun t _ => ?_
        have ht : t.val ≤ r := Nat.le_of_lt_succ t.isLt
        exact (evolve_upper A X t.val ht).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ht)
            (energy_nonneg X))
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one, mul_comm]

end Pisier
