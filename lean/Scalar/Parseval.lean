import Scalar.Basic

/-! Character orthogonality, Parseval and bounds for translated sums on a cyclic group. -/

noncomputable section
namespace Pisier.Scalar

variable {N b C : ℕ} [NeZero N]

/-- Orthogonality with the frequency as summation variable. -/
theorem chi_orthogonal (x y : ZMod N) :
    (∑ u, chi u x * star (chi u y)) =
      if x = y then (Fintype.card (ZMod N) : ℂ) else 0 := by
  simp_rw [chi, mul_comm x, mul_comm y, Complex.star_def, ← AddChar.map_neg_eq_conj,
    ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub]
  rw [AddChar.sum_mulShift (x - y) (ZMod.isPrimitive_stdAddChar N)]
  by_cases h : x = y <;> simp [sub_eq_zero, h]

/-- Unnormalized Fourier coefficient. -/
def fourierCoeff (f : ZMod N → ℂ) (u : ZMod N) : ℂ := ∑ x, f x * star (chi u x)

private theorem coeff_pair (f : ZMod N → ℂ) (u : ZMod N) :
    fourierCoeff f u * star (fourierCoeff f u) =
      ∑ x, ∑ y, (f x * star (f y)) * (chi u y * star (chi u x)) := by
  rw [fourierCoeff, star_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

private theorem coeff_parseval_complex (f : ZMod N → ℂ) :
    (∑ u, fourierCoeff f u * star (fourierCoeff f u)) =
      (Fintype.card (ZMod N) : ℂ) * ∑ x, f x * star (f x) := by
  simp only [coeff_pair]
  rw [← Finset.sum_comm_cycle, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · rw [← Finset.mul_sum, chi_orthogonal, if_pos rfl, mul_comm]
  · intro y _ hy
    rw [← Finset.mul_sum, chi_orthogonal, if_neg hy, mul_zero]
  · simp

theorem coeff_parseval (f : ZMod N → ℂ) :
    (∑ u, ‖fourierCoeff f u‖ ^ 2) = (Fintype.card (ZMod N) : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
  have h := congrArg Complex.re (coeff_parseval_complex f)
  rw [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero, Complex.re_sum] at h
  simpa only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq] using h

private theorem coeff_shift (f : ZMod N → ℂ) (s u : ZMod N) :
    fourierCoeff (fun j => f (j + s)) u = chi u s * fourierCoeff f u := by
  unfold fourierCoeff
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight s) _ _ ?_
  intro j
  change f (j + s) * star (chi u j) = chi u s * (f (j + s) * star (chi u (j + s)))
  have h : chi u j = chi u (j + s) * star (chi u s) := by
    unfold chi
    rw [Complex.star_def, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
      ← sub_eq_add_neg, ← sub_mul, add_sub_cancel_right]
  rw [h, star_mul', star_star]
  ring

private theorem coeff_row (x : Row N b) (a : Fin b → ℂ) (f : ZMod N → ℂ) (u : ZMod N) :
    fourierCoeff (fun j => ∑ i, a i * f (j + (x i).1)) u =
      (∑ i, a i * chi u (x i).1) * fourierCoeff f u := by
  calc
    _ = ∑ i, a i * fourierCoeff (fun j => f (j + (x i).1)) u := by
      simp only [fourierCoeff, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ = _ := by simp only [coeff_shift, Finset.sum_mul, mul_assoc]

private theorem avg_spectrum (f : ZMod N → ℂ) :
    avg (fun j => ‖f j‖ ^ 2) =
      (∑ u, ‖fourierCoeff f u‖ ^ 2) / (Fintype.card (ZMod N) : ℝ) ^ 2 := by
  have hn : 0 < (Fintype.card (ZMod N) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [avg, coeff_parseval, sq (Fintype.card (ZMod N) : ℝ), ← div_div,
    mul_div_cancel_left₀ _ hn.ne']

private theorem avg_rows_spectrum (hc : 0 < C) (g : Fin C × ZMod N → ℂ) :
    avg (fun p => ‖g p‖ ^ 2) =
      (∑ u, avg (fun c => ‖fourierCoeff (fun j => g (c, j)) u‖ ^ 2)) /
        (Fintype.card (ZMod N) : ℝ) ^ 2 := by
  have hn : 0 < (Fintype.card (ZMod N) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hk : 0 < (Fintype.card (Fin C) : ℝ) := Nat.cast_pos.mpr (by simpa using hc)
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div,
    Finset.sum_comm (γ := ZMod N) (α := Fin C)]
  have he (c : Fin C) := coeff_parseval (fun j => g (c, j))
  simp only [he, ← Finset.mul_sum]
  field_simp

private theorem avg_times (g : Fin C → ℝ) (s : ℝ) :
    avg (fun c => g c * s) = avg g * s := by
  rw [avg, avg, ← Finset.sum_mul, div_mul_eq_mul_div]

/-- Bounds are required only at frequencies which may contribute to the energy.
For a centered input the zero frequency imposes no constraint. -/
theorem convolution_bounds (hc : 0 < C) (x : Fin C → Row N b) (a : Fin C → Fin b → ℂ)
    (f : ZMod N → ℂ) (L H : ℝ)
    (h : ∀ u : ZMod N, (u ≠ 0 ∨ (∑ j, f j) ≠ 0) →
      L ≤ avg (fun c => ‖∑ i, a c i * chi u (x c i).1‖ ^ 2) ∧
      avg (fun c => ‖∑ i, a c i * chi u (x c i).1‖ ^ 2) ≤ H) :
    let y := fun p : Fin C × ZMod N => ∑ i, a p.1 i * f (p.2 + (x p.1 i).1)
    L * avg (fun j => ‖f j‖ ^ 2) ≤ avg (fun p => ‖y p‖ ^ 2) ∧
      avg (fun p => ‖y p‖ ^ 2) ≤ H * avg (fun j => ‖f j‖ ^ 2) := by
  intro y
  have hy (c : Fin C) (u : ZMod N) : fourierCoeff (fun j => y (c, j)) u =
      (∑ i, a c i * chi u (x c i).1) * fourierCoeff f u := coeff_row (x c) (a c) f u
  let W (u : ZMod N) := avg (fun c => ‖∑ i, a c i * chi u (x c i).1‖ ^ 2)
  have hu (u : ZMod N) :
      L * ‖fourierCoeff f u‖ ^ 2 ≤ W u * ‖fourierCoeff f u‖ ^ 2 ∧
      W u * ‖fourierCoeff f u‖ ^ 2 ≤ H * ‖fourierCoeff f u‖ ^ 2 := by
    by_cases hp : u ≠ 0 ∨ (∑ j, f j) ≠ 0
    · exact ⟨mul_le_mul_of_nonneg_right (h u hp).1 (sq_nonneg _),
        mul_le_mul_of_nonneg_right (h u hp).2 (sq_nonneg _)⟩
    · have h₀ : u = 0 := not_ne_iff.mp (fun hn => hp (Or.inl hn))
      have hf : (∑ j, f j) = 0 := not_ne_iff.mp (fun hn => hp (Or.inr hn))
      have hz : fourierCoeff f u = 0 := by simp [fourierCoeff, h₀, chi, hf]
      simp [hz]
  rw [avg_rows_spectrum hc y, avg_spectrum f]
  simp only [hy, norm_mul, mul_pow, avg_times]
  constructor
  · rw [← mul_div_assoc, Finset.mul_sum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => (hu u).1) (sq_nonneg _)
  · rw [← mul_div_assoc, Finset.mul_sum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => (hu u).2) (sq_nonneg _)

end Pisier.Scalar
