import Pisier.Center
import Pisier.Mix

/-! Regular incidence systems. All input and output sums use counting measure. -/

noncomputable section
namespace Pisier
open Matrix
open scoped Matrix

variable {ι ω m : Type} [Fintype ι] [Fintype ω] [Fintype m]
    {S : ω → Finset ι} {b d ε : ℝ}

/-- The spectral hypothesis concerns only scalar functions of mean zero.
Here b is the row size and d is the common column degree. -/
structure Incidence (S : ω → Finset ι) (b d ε : ℝ) : Prop where
  row_pos : 0 < b
  degree_nonneg : 0 ≤ d
  error_nonneg : 0 ≤ ε
  row : ∀ t, ((S t).card : ℝ) = b
  regular : ∀ a : ι → ℝ, (∑ t, ∑ i : S t, a i) = d * ∑ i, a i
  centered : ∀ g : ι → ℂ, (∑ i, g i) = 0 →
    (∑ t, ‖∑ i : S t, g i‖ ^ 2) ≤ d * (1 + ε) * (∑ i, ‖g i‖ ^ 2)

theorem Incidence.count (s : Incidence S b d ε) :
    d * (Fintype.card ι : ℝ) = (Fintype.card ω : ℝ) * b := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
    mul_one, s.row] using (s.regular (fun _ => 1)).symm

variable [Nonempty ι] [DecidableEq ι]

/-- Average off-diagonal overlap. The coefficient of the individual energy is
ε, not 1 + ε, because the diagonal has been subtracted exactly. -/
theorem Incidence.overlap (s : Incidence S b d ε) (F : ι → Matrix m m ℂ)
    (hf : ∀ i, (F i)ᴴ = F i) (T R : ℝ)
    (ht : (∑ i, hs (F i)) ≤ (Fintype.card ι : ℝ) * T)
    (hr : hs (∑ i, F i) ≤ (Fintype.card ι : ℝ) ^ 2 * R) :
    (∑ t, cross (fun i : S t => F i)) ≤ (Fintype.card ω : ℝ) * b * (ε * T + b * R) := by
  have hn : (Fintype.card ι : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hμ := div_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ω))
    (sq_nonneg b)) (sq_nonneg (Fintype.card ι : ℝ))
  have z := centered_mixing S s.degree_nonneg s.error_nonneg s.row s.regular s.centered
  refine (mix_cross S F _ _ hf z).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left ht (mul_nonneg s.degree_nonneg s.error_nonneg))
    (mul_le_mul_of_nonneg_left hr hμ)).trans_eq ?_
  rw [← mul_assoc _ ((Fintype.card ι : ℝ) ^ 2) R, div_mul_cancel₀ _ hn,
    mul_mul_mul_comm d ε, s.count]
  ring

/-- Full second moment of neighborhood sums, used for the fourth moment test. -/
theorem Incidence.energy (s : Incidence S b d ε) (F : ι → Matrix m m ℂ)
    (hf : ∀ i, (F i)ᴴ = F i) (T R : ℝ)
    (ht : (∑ i, hs (F i)) ≤ (Fintype.card ι : ℝ) * T)
    (hr : hs (∑ i, F i) ≤ (Fintype.card ι : ℝ) ^ 2 * R) :
    (∑ t, hs (∑ i : S t, F i)) ≤
      (Fintype.card ω : ℝ) * b * ((1 + ε) * T + b * R) := by
  have decomp (t : ω) := hs_diag_add_cross (fun i : S t => F i) (fun i => hf i)
  simp only [← decomp, Finset.sum_add_distrib]
  rw [s.regular (fun i => hs (F i))]
  refine (add_le_add (mul_le_mul_of_nonneg_left ht s.degree_nonneg)
    (s.overlap F hf T R ht hr)).trans_eq ?_
  rw [← mul_assoc d, s.count]
  ring

end Pisier
