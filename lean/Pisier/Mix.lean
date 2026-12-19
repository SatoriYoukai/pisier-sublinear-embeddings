import Pisier.Basic

/-! Lifting a scalar mixing bound to ordered overlaps of Hermitian matrices. -/

namespace Pisier
open scoped Matrix

variable {ι ω m : Type} [Fintype ι] [Fintype ω] [Fintype m]

private theorem mix_diag [DecidableEq ι] (f : ι → ℝ) (i : ι) :
    f i + (∑ j, if i = j then 0 else f j) = ∑ j, f j := by
  rw [← Fintype.sum_ite_eq i f, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases h : i = j <;> simp [h]

/-- Adding back the diagonal recovers the energy of the sum. -/
theorem hs_diag_add_cross [DecidableEq ι] (F : ι → Matrix m m ℂ)
    (hh : ∀ i, (F i)ᴴ = F i) :
    (∑ i, hs (F i)) + cross F = hs (∑ i, F i) := by
  unfold hs cross
  rw [Matrix.conjTranspose_sum]
  simp only [hh]
  rw [Matrix.sum_mul]
  simp only [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => mix_diag (fun j => (F i * F j).trace.re) i

private theorem mix_entries (G : ι → Matrix m m ℂ) :
    (∑ i, hs (G i)) = ∑ a, ∑ b, ∑ i, ‖G i a b‖ ^ 2 := by
  simp only [hs_eq_sum]
  exact (Finset.sum_comm_cycle (f := fun a b i => ‖G i a b‖ ^ 2)).symm

/-- Apply the scalar bound in each matrix entry. The neighborhood diagonal
terms cancel exactly, with no sign restrictions on the two coefficients. -/
theorem mix_cross [DecidableEq ι] (S : ω → Finset ι) (F : ι → Matrix m m ℂ) (ε μ : ℝ)
    (hh : ∀ i, (F i)ᴴ = F i)
    (hm : ∀ f : ι → ℂ, (∑ t, ‖∑ i : S t, f i‖ ^ 2) ≤
      (∑ t, ∑ i : S t, ‖f i‖ ^ 2) + ε * (∑ i, ‖f i‖ ^ 2) + μ * ‖∑ i, f i‖ ^ 2) :
    (∑ t, cross (fun i : S t => F i)) ≤ ε * (∑ i, hs (F i)) + μ * hs (∑ i, F i) := by
  have hfull : (∑ t, ∑ i : S t, hs (F i)) + (∑ t, cross (fun i : S t => F i)) =
      ∑ t, hs (∑ i : S t, F i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ =>
      hs_diag_add_cross (fun i : S t => F i) (fun i => hh i)
  have hdiag : (∑ t, ∑ i : S t, hs (F i)) =
      ∑ a, ∑ b, ∑ t, ∑ i : S t, ‖F i a b‖ ^ 2 := by
    calc
      _ = ∑ t, ∑ a, ∑ b, ∑ i : S t, ‖F i a b‖ ^ 2 :=
        Finset.sum_congr rfl fun t _ => mix_entries (fun i : S t => F i)
      _ = _ := (Finset.sum_comm_cycle (f := fun a b t => ∑ i : S t, ‖F i a b‖ ^ 2)).symm
  refine le_of_add_le_add_left (a := ∑ t, ∑ i : S t, hs (F i)) ?_
  rw [hfull, ← add_assoc, hdiag, mix_entries (fun t => ∑ i : S t, F i),
    mix_entries F, hs_eq_sum]
  simp only [Matrix.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  simpa only [Finset.mul_sum] using hm (fun i => F i a b)

end Pisier
