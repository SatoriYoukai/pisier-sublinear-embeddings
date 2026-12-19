import Pisier.Test
import Pisier.Fourier
import Pisier.Pair
import Pisier.Small

/-! Summing the normalized fourth moment over a regular incidence system. -/

namespace Pisier
open scoped Matrix ComplexOrder MatrixOrder

variable {ι ω m n : Type} [Fintype m] [Fintype n]

private theorem fourth_scale (a : ℝ) (X : Matrix m n ℂ) :
    hs ((a • X) * (a • X)ᴴ) = (a ^ 2) ^ 2 * hs (X * Xᴴ) := by
  simp only [hs, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  ring

variable {b : ℕ} [NeZero (8 * b ^ 3)]

-- Average first in the cyclic variable and reindex both Grams by the neighborhood.
private theorem fourth_row (S : ω → Finset ι) (e : ∀ t, Fin b ≃ ↥(S t))
    (Y : ι → Matrix m n ℂ) (hb : 0 < b) (t : ω) :
    (∑ u : ZMod (8 * b ^ 3), hs (test S e Y (t, u) * (test S e Y (t, u))ᴴ)) ≤
      ((b : ℝ) ^ 2)⁻¹ * (Fintype.card (ZMod (8 * b ^ 3)) : ℝ) *
        (hs (∑ i : S t, Y i * (Y i)ᴴ) + hs (∑ i : S t, (Y i)ᴴ * Y i)) := by
  have ha : ((Real.sqrt (b : ℝ))⁻¹ ^ 2) ^ 2 = ((b : ℝ) ^ 2)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg b), inv_pow]
  let A : Fin b → Matrix m n ℂ := fun i => Y (e t i)
  have hl : (∑ i, A i * (A i)ᴴ) = ∑ i : S t, Y i * (Y i)ᴴ :=
    (e t).sum_comp (fun i : S t => Y i * (Y i)ᴴ)
  have hr : (∑ i, (A i)ᴴ * A i) = ∑ i : S t, (Y i)ᴴ * Y i :=
    (e t).sum_comp (fun i : S t => (Y i)ᴴ * Y i)
  simp only [test, fourth_scale, ha]
  rw [← Finset.mul_sum, fourth_expansion A phase (phase_four hb),
    mul_assoc (((b : ℝ) ^ 2)⁻¹), ← hl, ← hr]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (fourth_pairs A) (Nat.cast_nonneg _))
    (inv_nonneg.mpr (sq_nonneg _))

private theorem fourth_factor {B : ℝ} (hB : 0 < B) (w z D L Γ ε : ℝ) :
    (B ^ 2)⁻¹ * z * (w * B * ((1 + ε) * (L ^ 2 * Γ * D) + B * (Γ ^ 2 * D)) +
      w * B * ((1 + ε) * (L ^ 2 * Γ * D) + B * (Γ ^ 2 * D))) =
    w * z * D * (2 * (Γ ^ 2 + (1 + ε) * L ^ 2 * Γ / B)) := by
  have hd : ((1 + ε) * L ^ 2 * Γ / B) * B ^ 2 = (1 + ε) * L ^ 2 * Γ * B := by
    rw [sq B, ← mul_assoc, div_mul_cancel₀ _ hB.ne']
  rw [mul_assoc ((B ^ 2)⁻¹), ← div_eq_inv_mul, div_eq_iff (pow_ne_zero 2 hB.ne'),
    mul_assoc (w * z * D), mul_assoc (2 : ℝ), add_mul (Γ ^ 2), hd]
  ring

variable [Fintype ι] [Fintype ω] [Nonempty ι] [DecidableEq ι] [DecidableEq m] [DecidableEq n]

/-- The local fourth-moment estimate, in counting measure. Both Gram
contributions use the row dimension, including for rectangular input. -/
theorem fourth_test {d ε Γ L : ℝ} (S : ω → Finset ι) (e : ∀ t, Fin b ≃ ↥(S t))
    (s : Incidence S (b : ℝ) d ε) (Y : ι → Matrix m n ℂ) (hΓ : 0 ≤ Γ)
    (hsmall : ∀ i, Y i * (Y i)ᴴ ≤ (L ^ 2) • (1 : Matrix m m ℂ))
    (hleft : (∑ i, Y i * (Y i)ᴴ) ≤ ((Fintype.card ι : ℝ) * Γ) • (1 : Matrix m m ℂ))
    (hright : (∑ i, (Y i)ᴴ * Y i) ≤ ((Fintype.card ι : ℝ) * Γ) • (1 : Matrix n n ℂ)) :
    (∑ p, hs (test S e Y p * (test S e Y p)ᴴ)) ≤
      (Fintype.card (ω × ZMod (8 * b ^ 3)) : ℝ) * (Fintype.card m : ℝ) *
        (2 * (Γ ^ 2 + (1 + ε) * L ^ 2 * Γ / (b : ℝ))) := by
  have hG := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) hΓ
  obtain ⟨ht₁, ht₂, hr₁, hr₂⟩ := small_energy Y L _ hG hsmall hleft hright
  let T := L ^ 2 * Γ * (Fintype.card m : ℝ)
  let R := Γ ^ 2 * (Fintype.card m : ℝ)
  have ht : L ^ 2 * ((Fintype.card ι : ℝ) * Γ) * (Fintype.card m : ℝ) =
      (Fintype.card ι : ℝ) * T := by unfold T; ring
  have hr : ((Fintype.card ι : ℝ) * Γ) ^ 2 * (Fintype.card m : ℝ) =
      (Fintype.card ι : ℝ) ^ 2 * R := by unfold R; ring
  rw [ht] at ht₁ ht₂
  rw [hr] at hr₁ hr₂
  have hl := s.energy (fun i => Y i * (Y i)ᴴ) (fun i => by simp) T R ht₁ hr₁
  have hc := s.energy (fun i => (Y i)ᴴ * Y i) (fun i => by simp) T R ht₂ hr₂
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun t _ => fourth_row S e Y (Nat.cast_pos.mp s.row_pos) t).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add hl hc)
    (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Nat.cast_nonneg _))).trans_eq ?_
  rw [Fintype.card_prod, Nat.cast_mul]
  exact fourth_factor s.row_pos _ _ _ L Γ ε

end Pisier
