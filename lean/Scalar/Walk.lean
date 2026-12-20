import Scalar.WalkStep

/-! Second moment and exponential moment of the sum on the full product space. -/

noncomputable section
namespace Pisier.Scalar
namespace WalkAux

variable {α : Type} [Fintype α]

private theorem avg_paths {n : ℕ} (F : (Fin (n + 1) → α) → ℝ) :
    avg F = avg (fun w : Fin n → α => avg (fun a : α => F (Fin.cons a w))) := by
  have he := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => α))
    (fun z => F (Fin.cons z.1 z.2)) F (fun _ => rfl)
  rw [Fintype.sum_prod_type_right] at he
  unfold avg
  rw [← he, ← Finset.sum_div, div_div]
  simp only [Fintype.card_fun, Fintype.card_fin, pow_succ', Nat.cast_mul]

private theorem avg_le {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

private theorem avg_scale (c : ℝ) (f : α → ℝ) :
    avg (fun a => c * f a) = c * avg f := by
  unfold avg
  rw [← Finset.mul_sum, mul_div_assoc]

theorem avg_divide (f : α → ℝ) (c : ℝ) :
    avg (fun a => f a / c) = avg f / c := by
  unfold avg
  rw [← Finset.sum_div, div_right_comm]

private theorem avg_fixed [Nonempty α] (c : ℝ) : avg (fun _ : α => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    div_eq_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), mul_comm]

private theorem avg_shift [Nonempty α] (f : α → ℝ) (c : ℝ) :
    avg (fun a => f a + c) = avg f + c := by
  have h := avg_fixed (α := α) c
  unfold avg at h ⊢
  rw [Finset.sum_add_distrib, add_div, h]

def total (Y : α → ℂ) {n : ℕ} (w : Fin n → α) : ℂ := ∑ i, Y (w i)

variable (Y : α → ℂ) (hy : ∀ a, ‖Y a‖ = 1) (hc : (∑ a, Y a) = 0)

omit [Fintype α] in
private theorem total_cons {n : ℕ} (a : α) (w : Fin n → α) :
    total Y (Fin.cons a w : Fin (n + 1) → α) = Y a + total Y w := by
  simp only [total, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

include hy in
omit [Fintype α] in
private theorem total_norm {n : ℕ} (w : Fin n → α) : ‖total Y w‖ ≤ (n : ℝ) := by
  unfold total
  refine (norm_sum_le _ _).trans_eq ?_
  simp [hy]

variable [Nonempty α]

include hc in
private theorem avg_affine (x : ℂ) (d k : ℝ) :
    avg (fun a => d + k * proj x (Y a)) = d := by
  have h := avg_fixed (α := α) d
  unfold avg at h ⊢
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, proj_sum Y hc, mul_zero, add_zero, h]

include hy hc

private theorem square_step (x : ℂ) :
    avg (fun a => ‖Y a + x‖ ^ 2) = ‖x‖ ^ 2 + 1 := by
  have h (a : α) := square_add x (Y a) (hy a)
  simp only [h]
  exact avg_affine Y hc x _ _

theorem square_mean (n : ℕ) :
    avg (fun w : Fin n → α => ‖total Y w‖ ^ 2) = (n : ℝ) := by
  induction n with
  | zero => simp [total, avg_fixed]
  | succ n ih =>
    rw [avg_paths]
    simp only [total_cons, square_step Y hy hc, avg_shift, ih, Nat.cast_succ]

private theorem exp_step {b n : ℝ} (hb : 0 < b) (hn : 0 ≤ n) (x : ℂ) (hx : ‖x‖ ≤ n) :
    avg (fun a => Real.exp (rate b (n + 1) * ‖Y a + x‖ ^ 2)) ≤
      Real.exp (1 / (16 * b)) * Real.exp (rate b n * ‖x‖ ^ 2) := by
  refine le_trans ?_ (avg_affine Y hc x _ (slope (rate b (n + 1)) ‖x‖)).le
  exact avg_le fun a => exp_add_bound hb hn x (Y a) hx (hy a)

theorem exp_mean {b : ℝ} (hb : 0 < b) (n : ℕ) :
    avg (fun w : Fin n → α => Real.exp (rate b n * ‖total Y w‖ ^ 2)) ≤
      Real.exp ((n : ℝ) * (1 / (16 * b))) := by
  induction n with
  | zero => simp [total, avg_fixed]
  | succ n ih =>
    rw [avg_paths, Nat.cast_succ]
    simp only [total_cons]
    calc
      _ ≤ avg (fun w : Fin n → α =>
          Real.exp (1 / (16 * b)) * Real.exp (rate b n * ‖total Y w‖ ^ 2)) :=
        avg_le fun w => exp_step Y hy hc hb (Nat.cast_nonneg n) _ (total_norm Y hy w)
      _ = Real.exp (1 / (16 * b)) *
          avg (fun w : Fin n → α => Real.exp (rate b n * ‖total Y w‖ ^ 2)) := avg_scale _ _
      _ ≤ Real.exp (1 / (16 * b)) * Real.exp ((n : ℝ) * (1 / (16 * b))) :=
        mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; exact congrArg Real.exp (by ring)

end WalkAux
open WalkAux

/-- For independent uniform draws, the normalized squared length has mean one
and a uniform bound on its exponential moment at 1/32. -/
theorem walk {α : Type} [Fintype α] [Nonempty α] {b : ℕ} (hb : 0 < b)
    (Y : α → ℂ) (hy : ∀ a, ‖Y a‖ = 1) (hc : (∑ a, Y a) = 0) :
    avg (score b Y) = 1 ∧ avg (fun w => Real.exp (score b Y w / 32)) ≤ Real.exp (1 / 16) := by
  have hp : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  constructor
  · change avg (fun w : Fin b → α => ‖total Y w‖ ^ 2 / (b : ℝ)) = 1
    rw [avg_divide, square_mean Y hy hc b, div_self hp.ne']
  · have he (w : Fin b → α) : score b Y w / 32 =
        rate b b * ‖total Y w‖ ^ 2 := by
      change ‖total Y w‖ ^ 2 / (b : ℝ) / 32 = _
      unfold rate
      rw [show (16 : ℝ) * ((b : ℝ) + b) = b * (32 : ℝ) by ring,
        div_div, div_eq_mul_inv, one_div, mul_comm]
    simp only [he]
    refine (exp_mean Y hy hc hp b).trans_eq ?_
    exact congrArg Real.exp (by rw [← div_div, mul_div_cancel₀ _ hp.ne'])

end Pisier.Scalar
