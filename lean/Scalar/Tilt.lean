import Scalar.Basic

/-! A uniform two-sided exponential tilt from one positive exponential moment. -/

noncomputable section
namespace Pisier.Scalar

-- The bound holds globally. No boundedness of X is assumed.
private theorem tilt_exp (u : ℝ) :
    Real.exp u ≤ 1 + u + u ^ 2 * Real.exp |u| := by
  have h : Real.exp u - 1 ≤ u * Real.exp u := by
    have h₀ := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg u) (Real.exp_pos u).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h₀
    linarith only [h₀]
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    have h₁ := mul_le_mul_of_nonneg_left h hu
    linarith only [h, h₁]
  · have h₁ := mul_le_mul_of_nonpos_left (Real.add_one_le_exp u) hu
    have h₂ := le_mul_of_one_le_right (sq_nonneg u) (Real.one_le_exp (abs_nonneg u))
    linarith only [h, h₁, h₂]

private theorem tilt_square {x : ℝ} (hx : 0 ≤ x) :
    (x + 1) ^ 2 ≤ 128 ^ 2 * Real.exp ((x + 1) / 64) := by
  have h : x + 1 ≤ 128 * Real.exp ((x + 1) / 128) := by
    linarith only [Real.add_one_le_exp ((x + 1) / 128)]
  have h₂ := pow_le_pow_left₀ (add_nonneg hx zero_le_one) h 2
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add,
    show (x + 1) / 128 + (x + 1) / 128 = (x + 1) / 64 by ring] at h₂
  exact h₂

-- Split the exponent budget evenly between the square and the exponential remainder.
private theorem tilt_point {t s x : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 64)
    (hs : |s| = 1) (hx : 0 ≤ x) :
    Real.exp (t * (s * (x - 1))) ≤
      1 + t * s * (x - 1) + (t ^ 2 * 128 ^ 2 * Real.exp (1 / 32)) * Real.exp (x / 32) := by
  let u := t * (s * (x - 1))
  have hu : |u| ≤ t * (x + 1) := by
    rw [show u = t * (s * (x - 1)) from rfl, abs_mul, abs_mul, abs_of_nonneg ht, hs, one_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) ht
  have hsmall : |u| ≤ (x + 1) / 64 := by
    refine (hu.trans (mul_le_mul_of_nonneg_right ht' (add_nonneg hx zero_le_one))).trans_eq ?_
    ring
  have hsq : u ^ 2 ≤ (t * (x + 1)) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg u) hu 2
  have he :
      Real.exp ((x + 1) / 64) * Real.exp ((x + 1) / 64) =
        Real.exp (1 / 32) * Real.exp (x / 32) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  refine (tilt_exp u).trans (add_le_add (le_of_eq ?_) ?_)
  · unfold u
    rw [mul_assoc t]
  · calc
      u ^ 2 * Real.exp |u| ≤ (t * (x + 1)) ^ 2 * Real.exp ((x + 1) / 64) :=
        mul_le_mul hsq (Real.exp_le_exp.mpr hsmall) (Real.exp_pos _).le (sq_nonneg _)
      _ ≤ t ^ 2 * (128 ^ 2 * Real.exp ((x + 1) / 64)) * Real.exp ((x + 1) / 64) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (tilt_square hx) (sq_nonneg _)) (Real.exp_pos _).le
      _ = t ^ 2 * 128 ^ 2 * (Real.exp ((x + 1) / 64) * Real.exp ((x + 1) / 64)) := by ring
      _ = _ := by rw [he]; ring

private def tiltK : ℝ := 128 ^ 2 * Real.exp (3 / 32)

section Average

variable {α : Type} [Fintype α] [Nonempty α]

private theorem tilt_affine (X F : α → ℝ) (a b : ℝ) (h : avg X = 1) :
    avg (fun x => 1 + a * (X x - 1) + b * F x) = 1 + b * avg F := by
  have hn : 0 < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold avg at h ⊢
  have hsum := (div_eq_iff hn.ne').mp h
  rw [one_mul] at hsum
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hsum, sub_self, mul_zero,
    add_zero, add_div, div_self hn.ne', mul_div_assoc]

private theorem tilt_center {t s : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 64) (hs : |s| = 1)
    (X : α → ℝ) (hx : ∀ x, 0 ≤ X x) (h : avg X = 1)
    (hexp : avg (fun x => Real.exp (X x / 32)) ≤ Real.exp (1 / 16)) :
    avg (fun x => Real.exp (t * (s * (X x - 1)))) ≤ Real.exp (tiltK * t ^ 2) := by
  let B := t ^ 2 * 128 ^ 2 * Real.exp (1 / 32)
  let F := fun x => Real.exp (X x / 32)
  have hB : 0 ≤ B := by unfold B; positivity
  calc
    _ ≤ avg (fun x => 1 + t * s * (X x - 1) + B * F x) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ =>
        tilt_point ht ht' hs (hx x)) (Nat.cast_nonneg _)
    _ = 1 + B * avg F := tilt_affine X F _ _ h
    _ ≤ 1 + B * Real.exp (1 / 16) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp hB)
    _ = tiltK * t ^ 2 + 1 := by
      unfold B tiltK
      rw [show (3 : ℝ) / 32 = 1 / 32 + 1 / 16 by ring, Real.exp_add]
      ring
    _ ≤ _ := Real.add_one_le_exp _

end Average

/-- The same positive tilt and decay rate work for both signs and for all
finite sample spaces meeting the three moment hypotheses. -/
theorem tilt_exists {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1 / 2) :
    ∃ t rate : ℝ, 0 < t ∧ 0 < rate ∧
      ∀ {α : Type} [Fintype α] [Nonempty α] (X : α → ℝ),
        (∀ x, 0 ≤ X x) → avg X = 1 →
        avg (fun x => Real.exp (X x / 32)) ≤ Real.exp (1 / 16) →
        ∀ s : ℝ, |s| = 1 →
          avg (fun x => Real.exp (t * (s * (X x - 1) - δ))) ≤ Real.exp (-rate) := by
  have hk : 128 ^ 2 ≤ tiltK := by
    unfold tiltK
    exact le_mul_of_one_le_right (sq_nonneg (128 : ℝ))
      (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 3 / 32))
  have hk' : 0 < tiltK := lt_of_lt_of_le (by norm_num) hk
  have hc : 0 < 2 * tiltK := mul_pos (by norm_num) hk'
  let t := δ / (2 * tiltK)
  have ht : 0 < t := div_pos hd hc
  have ht' : t ≤ 1 / 64 := by
    rw [show t = δ / (2 * tiltK) from rfl, div_le_iff₀ hc]
    linarith only [hu, hk]
  have he : δ = t * (2 * tiltK) := (div_mul_cancel₀ δ hc.ne').symm
  refine ⟨t, tiltK * t ^ 2, ht, mul_pos hk' (pow_pos ht 2), ?_⟩
  intro α _ _ X hx h hexp s hs
  have hp (x : α) : Real.exp (t * (s * (X x - 1) - δ)) =
      Real.exp (t * (s * (X x - 1))) * Real.exp (-(t * δ)) := by
    rw [mul_sub, sub_eq_add_neg, Real.exp_add]
  calc
    _ = avg (fun x => Real.exp (t * (s * (X x - 1)))) * Real.exp (-(t * δ)) := by
      simp only [avg, hp, ← Finset.sum_mul, div_mul_eq_mul_div]
    _ ≤ Real.exp (tiltK * t ^ 2) * Real.exp (-(t * δ)) :=
      mul_le_mul_of_nonneg_right (tilt_center ht.le ht' hs X hx h hexp) (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add, he]
      congr 1
      ring

end Pisier.Scalar
