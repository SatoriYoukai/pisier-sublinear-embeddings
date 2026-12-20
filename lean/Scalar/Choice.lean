import Scalar.Basic

/-! Simultaneous selection of good rows from exponential moment bounds. -/

noncomputable section
namespace Pisier.Scalar
open scoped Classical

variable {α J : Type} {C : ℕ}

-- The finite product measure is uniform on the full space of row sequences.
private theorem choice_avg_prod [Fintype α] (f : α → ℝ) :
    avg (fun x : Fin C → α => ∏ c, f (x c)) = (avg f) ^ C := by
  unfold avg
  rw [← Fintype.sum_pow f C, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_pow]

private theorem choice_avg_bound [Fintype α] [Nonempty α] [Fintype J]
    (f : α → ℝ) (v : J → α → ℝ) (h : ∀ x, f x ≤ ∑ j, v j x) :
    avg f ≤ ∑ j, avg (v j) := by
  unfold avg
  rw [← Finset.sum_div, Finset.sum_comm]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x)
    (Nat.cast_pos.mpr Fintype.card_pos).le

-- On a sequence of good rows, one failed strict inequality contributes at least 1.
private theorem choice_pointwise [Fintype J] (g : α → Prop) (z : J → α → ℝ)
    (x : Fin C → α) (h : (∀ c, g (x c)) → ¬ ∀ j, (∑ c, z j (x c)) < 0) :
    (∏ c, if g (x c) then (1 : ℝ) else 0) ≤ ∑ j, ∏ c, Real.exp (z j (x c)) := by
  have hnonneg (j : J) : 0 ≤ ∏ c, Real.exp (z j (x c)) :=
    Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  by_cases hx : ∀ c, g (x c)
  · obtain ⟨j, hj⟩ := not_forall.mp (h hx)
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => ∏ c, Real.exp (z k (x c)))
      (fun k _ => hnonneg k) (Finset.mem_univ j))
    rw [← Real.exp_sum]
    simp only [hx, if_true, Finset.prod_const_one]
    exact Real.one_le_exp (le_of_not_gt hj)
  · obtain ⟨c, hc⟩ := not_forall.mp hx
    rw [Finset.prod_eq_zero (f := fun d => if g (x d) then (1 : ℝ) else 0)
      (Finset.mem_univ c) (if_neg hc)]
    exact Finset.sum_nonneg fun j _ => hnonneg j

/-- One sequence satisfies every strict test and the good-row condition at every
coordinate. The tests on a single row may be arbitrarily dependent. -/
theorem choose_rows [Fintype α] [Nonempty α] [Fintype J]
    (g : α → Prop) (z : J → α → ℝ) (l : ℝ)
    (hg : Real.exp (-(l / 2)) ≤ avg (fun x => if g x then 1 else 0))
    (hz : ∀ j, avg (fun x => Real.exp (z j x)) ≤ Real.exp (-l))
    (hc : (Fintype.card J : ℝ) < Real.exp (l * C / 2)) :
    ∃ x : Fin C → α, (∀ c, g (x c)) ∧ ∀ j, (∑ c, z j (x c)) < 0 := by
  by_contra h
  let f : α → ℝ := fun x => if g x then 1 else 0
  let v : J → α → ℝ := fun j x => Real.exp (z j x)
  have hsum := choice_avg_bound (fun x : Fin C → α => ∏ c, f (x c))
    (fun j : J => fun x => ∏ c, v j (x c))
    (fun x => choice_pointwise g z x fun hx hj => h ⟨x, hx, hj⟩)
  simp only [choice_avg_prod] at hsum
  have hbad : Real.exp (-(l / 2)) ^ C ≤ (Fintype.card J : ℝ) * Real.exp (-l) ^ C := by
    calc
      _ ≤ (avg f) ^ C := pow_le_pow_left₀ (Real.exp_pos _).le hg C
      _ ≤ ∑ j, (avg (v j)) ^ C := hsum
      _ ≤ ∑ _j : J, Real.exp (-l) ^ C := by
        refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ ?_ (hz j) C
        unfold avg
        exact div_nonneg (Finset.sum_nonneg fun x _ => (Real.exp_pos (z j x)).le)
          (Nat.cast_nonneg _)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply (not_lt_of_ge hbad)
  refine (mul_lt_mul_of_pos_right hc (pow_pos (Real.exp_pos (-l)) C)).trans_eq ?_
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

end Pisier.Scalar
