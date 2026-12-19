import Pisier.Sidon
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Orthogonality of the phases in the local fourth-moment test. -/

noncomputable section
namespace Pisier

private theorem sum_std_mul_star {N : ℕ} [NeZero N] (x y : ZMod N) :
    (∑ t : ZMod N, ZMod.stdAddChar (t * x) * star (ZMod.stdAddChar (t * y))) =
      if x = y then (Fintype.card (ZMod N) : ℂ) else 0 := by
  simp_rw [Complex.star_def, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
    ← sub_eq_add_neg, ← mul_sub]
  rw [AddChar.sum_mulShift (x - y) (ZMod.isPrimitive_stdAddChar N)]
  by_cases h : x = y <;> simp [sub_eq_zero, h]

variable {b : ℕ} [NeZero (8 * b ^ 3)]

/-- The frequency `freq i` on the cyclic group of order `8 * b ^ 3`. -/
def phase (t : ZMod (8 * b ^ 3)) (i : Fin b) : ℂ :=
  ZMod.stdAddChar (t * (freq i : ZMod (8 * b ^ 3)))

theorem phase_exp (t : ℕ) (i : Fin b) :
    phase (t : ZMod (8 * b ^ 3)) i =
      Complex.exp (2 * Real.pi * Complex.I * ((t * freq i : ℕ) : ℂ) /
        ((8 * b ^ 3 : ℕ) : ℂ)) := by
  rw [phase, ← Nat.cast_mul, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]

@[simp] theorem norm_phase (t : ZMod (8 * b ^ 3)) (i : Fin b) : ‖phase t i‖ = 1 :=
  AddChar.norm_apply ZMod.stdAddChar (t * (freq i : ZMod (8 * b ^ 3)))

theorem phase_two (hb : 0 < b) (i j : Fin b) :
    (∑ t, phase t i * star (phase t j)) =
      if i = j then (Fintype.card (ZMod (8 * b ^ 3)) : ℂ) else 0 := by
  have hij : (freq i : ZMod (8 * b ^ 3)) = (freq j : ZMod (8 * b ^ 3)) ↔ i = j := by
    simpa [Nat.cast_add] using sidon hb i j i i
  simp only [phase, sum_std_mul_star, hij]

/-- Exactly the two pairings survive. Their intersection contributes just once. -/
theorem phase_four (hb : 0 < b) (i j k l : Fin b) :
    (∑ t, phase t i * star (phase t j) * (phase t k * star (phase t l))) =
      if (i = j ∧ k = l) ∨ (i = l ∧ k = j) then (Fintype.card (ZMod (8 * b ^ 3)) : ℂ)
      else 0 := by
  calc
    _ = ∑ t : ZMod (8 * b ^ 3),
          ZMod.stdAddChar (t * ((freq i + freq k : ℕ) : ZMod (8 * b ^ 3))) *
          star (ZMod.stdAddChar (t * ((freq j + freq l : ℕ) : ZMod (8 * b ^ 3)))) := by
        apply Finset.sum_congr rfl
        intro t _
        simp only [phase, Nat.cast_add, mul_add, AddChar.map_add_eq_mul, star_mul']
        exact mul_mul_mul_comm _ _ _ _
    _ = _ := by simp only [sum_std_mul_star, sidon hb i j k l]

end Pisier
