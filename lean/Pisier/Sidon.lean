import Mathlib

/-! Frequencies for the local fourth-moment test. -/

namespace Pisier

/-- A linear digit and a quadratic digit, with indices starting at one. -/
def freq {b : ℕ} (i : Fin b) : ℕ := (i.val + 1) + 2 * b * (i.val + 1) ^ 2

private theorem freq_pair_lt {b : ℕ} (hb : 0 < b) (i k : Fin b) :
    freq i + freq k < 8 * b ^ 3 := by
  have h (t : Fin b) : freq t ≤ b + 2 * b * b ^ 2 := by
    have ht : t.val + 1 ≤ b := t.isLt
    exact Nat.add_le_add ht (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2))
  have hc : b ≤ b ^ 3 := Nat.le_self_pow (by decide) b
  exact lt_of_le_of_lt (Nat.add_le_add (h i) (h k)) (by linarith only [hb, hc])

private theorem freq_pair_form {b : ℕ} (i k : Fin b) :
    freq i + freq k =
      i.val + k.val + 2 * b * ((i.val + 1) ^ 2 + (k.val + 1) ^ 2) + 2 := by
  unfold freq
  ring

private theorem first_of_pair {x y z w : ℕ} (hs : x + z = y + w)
    (hq : (x + 1) ^ 2 + (z + 1) ^ 2 = (y + 1) ^ 2 + (w + 1) ^ 2) :
    x = y ∨ x = w := by
  have hs' : (x : ℤ) + (z : ℤ) = (y : ℤ) + (w : ℤ) := by exact_mod_cast hs
  have hq' : ((x : ℤ) + 1) ^ 2 + ((z : ℤ) + 1) ^ 2 =
      ((y : ℤ) + 1) ^ 2 + ((w : ℤ) + 1) ^ 2 := by exact_mod_cast hq
  have hp : (2 : ℤ) * (((x : ℤ) - y) * ((x : ℤ) - w)) = 0 := by
    linear_combination hq' + ((x : ℤ) - y - w - z - 2) * hs'
  have h := (mul_eq_zero.mp hp).resolve_left (by norm_num)
  simp only [mul_eq_zero, sub_eq_zero] at h
  omega

/-- Equality of two frequency sums determines the unordered pair with multiplicities. -/
theorem sidon {b : ℕ} (hb : 0 < b) (i j k l : Fin b) :
    (((freq i + freq k : ℕ) : ZMod (8 * b ^ 3)) =
      ((freq j + freq l : ℕ) : ZMod (8 * b ^ 3))) ↔
      (i = j ∧ k = l) ∨ (i = l ∧ k = j) := by
  constructor
  · intro h
    have heq := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (freq_pair_lt hb i k),
      ZMod.val_natCast_of_lt (freq_pair_lt hb j l),
      freq_pair_form i k, freq_pair_form j l] at heq
    have hred := Nat.add_right_cancel heq
    -- Removing the common 2 before reducing modulo 2b also handles the top pair.
    have hs := congrArg (fun n : ℕ => n % (2 * b)) hred
    have hik : i.val + k.val < 2 * b := by omega
    have hjl : j.val + l.val < 2 * b := by omega
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hik, Nat.mod_eq_of_lt hjl] at hs
    rw [hs] at hred
    have hq := Nat.eq_of_mul_eq_mul_left (show 0 < 2 * b by positivity)
      (Nat.add_left_cancel hred)
    rcases first_of_pair hs hq with hij | hil
    · exact Or.inl ⟨Fin.ext hij, Fin.ext (by omega)⟩
    · exact Or.inr ⟨Fin.ext hil, Fin.ext (by omega)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [Nat.add_comm]

end Pisier
