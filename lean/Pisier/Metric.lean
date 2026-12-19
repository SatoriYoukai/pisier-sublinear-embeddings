import Pisier.Step
import Pisier.Holder

/-! Hilbert--Schmidt energy with the row dimension as trace normalization. -/

noncomputable section
namespace Pisier
open scoped Matrix

variable {ι m n : Type} [Fintype ι] [Fintype m] [Fintype n]

def energy (X : ι → Matrix m n ℂ) : ℝ :=
  (∑ i, hs (X i)) / ((Fintype.card ι : ℝ) * (Fintype.card m : ℝ))

def rms (X : ι → Matrix m n ℂ) : ℝ := Real.sqrt (energy X)

theorem energy_nonneg (X : ι → Matrix m n ℂ) : 0 ≤ energy X := by
  unfold energy
  exact div_nonneg (Finset.sum_nonneg fun i _ => hs_nonneg (X i))
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem rms_nonneg (X : ι → Matrix m n ℂ) : 0 ≤ rms X :=
  Real.sqrt_nonneg _

theorem rms_sq (X : ι → Matrix m n ℂ) : rms X ^ 2 = energy X :=
  Real.sq_sqrt (energy_nonneg X)

theorem rms_zero : rms (0 : ι → Matrix m n ℂ) = 0 := by
  simp [rms, energy, hs_eq_sum]

theorem rms_neg (X : ι → Matrix m n ℂ) : rms (-X) = rms X := by
  simp only [rms, energy, hs_eq_sum, Pi.neg_apply, Matrix.neg_apply, norm_neg]

theorem rms_mono {X Y : ι → Matrix m n ℂ} (h : ∀ i, hs (X i) ≤ hs (Y i)) :
    rms X ≤ rms Y := by
  unfold rms energy
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

-- Keep the denominator on both sides, including for empty index types.
private theorem neg_pairing_le (X Y : ι → Matrix m n ℂ) :
    -((∑ i, (X i * (Y i)ᴴ).trace.re) /
      ((Fintype.card ι : ℝ) * (Fintype.card m : ℝ))) ≤ rms Y * rms X := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (rms_nonneg Y) (rms_nonneg X))
  rw [neg_sq, div_pow, mul_pow (rms Y) (rms X), rms_sq, rms_sq, energy, energy,
    div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (hs_cauchy_sum X Y) (sq_nonneg _)

theorem rms_sub (X Y : ι → Matrix m n ℂ) : rms (X - Y) ≤ rms X + rms Y := by
  refine le_of_sq_le_sq ?_ (add_nonneg (rms_nonneg X) (rms_nonneg Y))
  rw [rms_sq, add_sq, rms_sq, rms_sq]
  simp only [energy, Pi.sub_apply, hs_sub_expand, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [add_div, sub_div, mul_div_assoc, mul_assoc 2 (rms X) (rms Y)]
  have h := neg_pairing_le X Y
  rw [mul_comm (rms Y) (rms X)] at h
  linarith only [h]

theorem rms_add (X Y : ι → Matrix m n ℂ) : rms (X + Y) ≤ rms X + rms Y := by
  simpa only [sub_neg_eq_add, rms_neg] using rms_sub X (-Y)

end Pisier
