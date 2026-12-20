import Scalar.Basic

/-! A uniform row has distinct spatial coordinates except on a set of mass at most b²/N. -/

noncomputable section
namespace Pisier.Scalar
open scoped Classical

private theorem collision_const {α : Type} [Fintype α] [Nonempty α] (c : ℝ) :
    avg (fun _ : α => c) = c := by
  rw [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private theorem collision_sub {α : Type} [Fintype α] (f g : α → ℝ) :
    avg (fun i => f i - g i) = avg f - avg g := by
  simp only [avg, Finset.sum_sub_distrib, sub_div]

private theorem collision_mono {α : Type} [Fintype α] {f g : α → ℝ} (h : ∀ i, f i ≤ g i) :
    avg f ≤ avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

private theorem collision_prod {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    avg f = avg (fun y : β => avg (fun x : α => f (x, y))) := by
  unfold avg
  rw [Fintype.sum_prod_type_right, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div]

variable {N b : ℕ}

private def goodRow (x : Row N b) : ℝ := if distinct x then 1 else 0

private theorem fresh_cons (x : Row N b) (a : Atom N)
    (ha : a.1 ∉ Finset.univ.image (fun i => (x i).1)) (hx : distinct x) :
    distinct (Fin.cons a x : Row N (b + 1)) := by
  change Function.Injective ((Prod.fst : Atom N → ZMod N) ∘ (Fin.cons a x : Row N (b + 1)))
  rw [Fin.comp_cons]
  refine Fin.cons_injective_of_injective ?_ hx
  rintro ⟨i, hi⟩
  exact ha (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)

variable [NeZero N]

private theorem collision_cons (f : Row N (b + 1) → ℝ) :
    avg f = avg (fun x : Row N b => avg (fun a : Atom N => f (Fin.cons a x))) := by
  let e : Atom N × Row N b ≃ Row N (b + 1) :=
    Fin.consEquiv (fun _ : Fin (b + 1) => Atom N)
  calc
    _ = avg (fun p : Atom N × Row N b => f (e p)) := by
      unfold avg
      rw [e.sum_comp f, Fintype.card_congr e]
    _ = _ := collision_prod (fun p : Atom N × Row N b => f (e p))

private theorem hit_mass (S : Finset (ZMod N)) :
    avg (fun a : Atom N => if a.1 ∈ S then 1 else 0) = (S.card : ℝ) / (N : ℝ) := by
  rw [collision_prod]
  change avg (fun _ : Bool => avg (fun z : ZMod N => if z ∈ S then 1 else 0)) = _
  rw [collision_const, avg, Finset.sum_boole, Finset.filter_mem_eq_of_subset
    (Finset.subset_univ S), ZMod.card]

-- With the tail fixed, a new collision costs at most the mass of its spatial image.
private theorem goodRow_step (x : Row N b) :
    goodRow x - (b : ℝ) / (N : ℝ) ≤
      avg (fun a : Atom N => goodRow (Fin.cons a x : Row N (b + 1))) := by
  let S := Finset.univ.image fun i => (x i).1
  have hs : S.card ≤ b := by
    calc
      _ ≤ (Finset.univ : Finset (Fin b)).card := Finset.card_image_le
      _ = _ := by simp
  calc
    _ ≤ goodRow x - (S.card : ℝ) / (N : ℝ) :=
      sub_le_sub_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr hs) (Nat.cast_nonneg _)) _
    _ = avg (fun a : Atom N => goodRow x - (if a.1 ∈ S then 1 else 0)) := by
      rw [collision_sub, collision_const, hit_mass]
    _ ≤ _ := by
      refine collision_mono fun a => ?_
      have h0 : 0 ≤ goodRow (Fin.cons a x : Row N (b + 1)) := by
        unfold goodRow
        split <;> simp
      by_cases hx : distinct x
      · by_cases ha : a.1 ∈ S
        · rw [goodRow, if_pos hx, if_pos ha, sub_self]
          exact h0
        · have hu := fresh_cons x a ha hx
          simp only [goodRow, if_pos hx, if_pos hu, if_neg ha, sub_zero, le_refl]
      · rw [goodRow, if_neg hx]
        refine le_trans ?_ h0
        exact sub_nonpos.mpr (by split <;> simp)

/-- The sign coordinate is unrestricted. Distinctness concerns only the ZMod samples. -/
theorem distinct_avg :
    1 - (b : ℝ) ^ 2 / (N : ℝ) ≤ avg (fun x : Row N b => if distinct x then 1 else 0) := by
  change 1 - (b : ℝ) ^ 2 / (N : ℝ) ≤ avg (fun x : Row N b => goodRow x)
  induction b with
  | zero =>
    have h (x : Row N 0) : goodRow x = 1 := by
      have hx : distinct x := by
        intro i
        exact Fin.elim0 i
      exact if_pos hx
    simp only [h, collision_const, Nat.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_div, sub_zero, le_refl]
  | succ b ih =>
    rw [collision_cons]
    calc
      _ ≤ 1 - (b : ℝ) ^ 2 / (N : ℝ) - (b : ℝ) / (N : ℝ) := by
        rw [sub_sub, ← add_div, Nat.cast_succ]
        refine sub_le_sub_left (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) _
        linarith only [Nat.cast_nonneg (α := ℝ) b]
      _ ≤ avg (fun x : Row N b => goodRow x) - (b : ℝ) / (N : ℝ) :=
        sub_le_sub_right ih _
      _ = avg (fun x : Row N b => goodRow x - (b : ℝ) / (N : ℝ)) := by
        rw [collision_sub, collision_const]
      _ ≤ _ := collision_mono goodRow_step

end Pisier.Scalar
