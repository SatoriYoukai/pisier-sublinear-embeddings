import Scalar.Coeff
import Frame.Scalar

/-! Sparse signed cyclic convolutions and their squared-modulus averages. -/

noncomputable section
namespace Pisier.Scalar
open Matrix
open scoped Matrix

variable {N b C : ℕ}

private def shiftAt (x : Fin C → Row N b) (p : Fin C × ZMod N) (i : Fin b) : ZMod N :=
  p.2 + (x p.1 i).1

private theorem shift_injective (x : Fin C → Row N b) (hx : ∀ c, distinct (x c))
    (p : Fin C × ZMod N) : Function.Injective (shiftAt x p) := by
  intro i j h
  change p.2 + (x p.1 i).1 = p.2 + (x p.1 j).1 at h
  exact hx p.1 (add_left_cancel h)

private def cyclic (x : Fin C → Row N b) : Matrix (Fin C × ZMod N) (ZMod N) ℂ :=
  Matrix.of fun p j => ∑ i, if shiftAt x p i = j then coeff x true p.1 i else 0

private theorem cyclic_entry (x : Fin C → Row N b) (hx : ∀ c, distinct (x c))
    (p : Fin C × ZMod N) (i : Fin b) :
    cyclic x p (shiftAt x p i) = coeff x true p.1 i := by
  rw [cyclic, Matrix.of_apply, Finset.sum_eq_single i]
  · exact if_pos rfl
  · intro j _ h
    exact if_neg fun he => h (shift_injective x hx p he)
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem cyclic_zero (x : Fin C → Row N b) (p : Fin C × ZMod N) (j : ZMod N)
    (hj : j ∉ Finset.univ.image (shiftAt x p)) : cyclic x p j = 0 := by
  rw [cyclic, Matrix.of_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  exact if_neg fun he => hj (Finset.mem_image.mpr ⟨i, hi, he⟩)

private theorem cyclic_mem (x : Fin C → Row N b) (p : Fin C × ZMod N) (j : ZMod N)
    (hj : cyclic x p j ≠ 0) : j ∈ Finset.univ.image (shiftAt x p) := by
  by_contra hn
  exact hj (cyclic_zero x p j hn)

variable [NeZero N]

private theorem cyclic_support (hb : 0 < b) (x : Fin C → Row N b)
    (hx : ∀ c, distinct (x c)) (p : Fin C × ZMod N) :
    supportRow (cyclic x) p = Finset.univ.image (shiftAt x p) := by
  ext j
  simp only [supportRow, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨cyclic_mem x p j, ?_⟩
  intro hj
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
  rw [cyclic_entry x hx]
  apply norm_pos_iff.mp
  rw [coeff_norm]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hb))

/- Restrict a row sum to the support and use the injective shift to reindex it.
This works both for the real mean and for the complex matrix actions. -/
private theorem cyclic_sum {A : Type} [AddCommMonoid A] (x : Fin C → Row N b)
    (hx : ∀ c, distinct (x c)) (p : Fin C × ZMod N)
    (g : ℂ → ZMod N → A) (hg : ∀ j, g 0 j = 0) :
    (∑ j, g (cyclic x p j) j) = ∑ i, g (coeff x true p.1 i) (shiftAt x p i) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (shiftAt x p)))
    (fun j _ hj => ?_)]
  · rw [Finset.sum_image (shift_injective x hx p).injOn]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cyclic_entry x hx]
  · rw [cyclic_zero x p j hj, hg]

private theorem cyclic_mean (hb : 0 < b) (hc : 0 < C)
    (x : Fin C → Row N b) (hx : ∀ c, distinct (x c)) (f : ZMod N → ℝ) :
    avg (fun p => ∑ j, ‖cyclic x p j‖ ^ 2 * f j) = avg f := by
  have hrow (p : Fin C × ZMod N) :
      (∑ j, ‖cyclic x p j‖ ^ 2 * f j) =
        ∑ i, (b : ℝ)⁻¹ * f (p.2 + (x p.1 i).1) := by
    refine (cyclic_sum x hx p (fun z j => ‖z‖ ^ 2 * f j) (by intro j; simp)).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (fun a : ℝ => a * f (shiftAt x p i)) (coeff_norm_sq x p.1 i)
  have hsum (c : Fin C) :
      (∑ t, ∑ j, ‖cyclic x (c, t) j‖ ^ 2 * f j) = ∑ t, f t := by
    have hshift (i : Fin b) :
        (∑ t, (b : ℝ)⁻¹ * f (t + (x c i).1)) = (b : ℝ)⁻¹ * ∑ t, f t := by
      rw [← Finset.mul_sum]
      exact congrArg ((b : ℝ)⁻¹ * ·) (Equiv.sum_comp (Equiv.addRight (x c i).1) f)
    simp_rw [hrow]
    rw [Finset.sum_comm]
    simp_rw [hshift]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel_left₀ (Nat.cast_pos.mpr hb : (0 : ℝ) < b).ne']
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  simp_rw [hsum]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_mul_left _ _ (Nat.cast_pos.mpr hc : (0 : ℝ) < C).ne'

private theorem cyclic_action (x : Fin C → Row N b) (hx : ∀ c, distinct (x c))
    (s : Bool) (f : ZMod N → ℂ) (p : Fin C × ZMod N) :
    ((if s then cyclic x else squaredModulus (cyclic x)) *ᵥ f) p =
      ∑ i, coeff x s p.1 i * f (p.2 + (x p.1 i).1) := by
  cases s
  · change (∑ j, ((‖cyclic x p j‖ ^ 2 : ℝ) : ℂ) * f j) = _
    have hc (i : Fin b) : coeff x false p.1 i = (((b : ℝ)⁻¹ : ℝ) : ℂ) := by
      change (b : ℝ)⁻¹ • (1 : ℂ) = _
      rw [Complex.real_smul, mul_one]
    refine (cyclic_sum x hx p (fun z j => ((‖z‖ ^ 2 : ℝ) : ℂ) * f j)
      (by intro j; simp)).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    have he := congrArg (fun a : ℝ => (a : ℂ)) (coeff_norm_sq x p.1 i)
    exact congrArg (fun a : ℂ => a * f (shiftAt x p i)) (he.trans (hc i).symm)
  · exact cyclic_sum x hx p (fun z j => z * f j) (fun _ => zero_mul _)

/-- Translate each of the C signed rows by every element of the cyclic group.
Distinct positions within each row give exactly b nonzero entries. Translation
invariance gives the mean identity with normalized counting measures. -/
theorem convolution_matrix (hb : 0 < b) (hc : 0 < C)
    (x : Fin C → Row N b) (hx : ∀ c, distinct (x c)) :
    ∃ U : Matrix (Fin C × ZMod N) (ZMod N) ℂ,
      (∀ p, (supportRow U p).card = b) ∧
      (∀ p i, U p i ≠ 0 → ‖U p i‖ = (Real.sqrt (b : ℝ))⁻¹) ∧
      (∀ f : ZMod N → ℝ, avg (fun p => ∑ i, ‖U p i‖ ^ 2 * f i) = avg f) ∧
      (∀ s : Bool, ∀ f : ZMod N → ℂ, ∀ p : Fin C × ZMod N,
        ((if s then U else squaredModulus U) *ᵥ f) p =
          ∑ i, coeff x s p.1 i * f (p.2 + (x p.1 i).1)) := by
  refine ⟨cyclic x, ?_, ?_, cyclic_mean hb hc x hx, cyclic_action x hx⟩
  · intro p
    rw [cyclic_support hb x hx, Finset.card_image_of_injective _ (shift_injective x hx p),
      Finset.card_univ, Fintype.card_fin]
  · intro p j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (cyclic_mem x p j hj)
    rw [cyclic_entry x hx, coeff_norm]

end Pisier.Scalar
