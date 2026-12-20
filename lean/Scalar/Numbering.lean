import Scalar.Basic
import Frame.Scalar

/-! Numbering the group and the replicated rows by consecutive integers. -/

namespace Pisier.Scalar
open Matrix
open scoped Matrix

variable {ι ω : Type} [Fintype ι] [Fintype ω] {k M b : ℕ} {ε : ℝ}

private theorem reindex_energy (U : Matrix ω ι ℂ) (p : Fin M ≃ ω) (q : Fin k ≃ ι)
    (f : Fin k → ℂ) :
    avg (fun i => ‖(U.submatrix p q *ᵥ f) i‖ ^ 2) =
      avg (fun i => ‖(U *ᵥ (f ∘ q.symm)) i‖ ^ 2) := by
  have h (i : Fin M) : (U.submatrix p q *ᵥ f) i = (U *ᵥ (f ∘ q.symm)) (p i) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    rw [← q.sum_comp (fun x => U (p i) x * (f ∘ q.symm) x)]
    simp
  rw [avg, avg, Fintype.card_congr p]
  simp only [h]
  exact congrArg (fun a : ℝ => a / (Fintype.card ω : ℝ))
    (p.sum_comp (fun i => ‖(U *ᵥ (f ∘ q.symm)) i‖ ^ 2))

theorem number_matrix {U : Matrix ω ι ℂ} (h : ScalarBounds U b ε)
    (hm : Fintype.card ω = M) (hk : Fintype.card ι = k) :
    ∃ V : Matrix (Fin M) (Fin k) ℂ, ScalarBounds V b ε := by
  let p : Fin M ≃ ω := (Fintype.equivFinOfCardEq hm).symm
  let q : Fin k ≃ ι := (Fintype.equivFinOfCardEq hk).symm
  let V := U.submatrix p q
  have e (f : Fin k → ℂ) :
      avg (fun i => ‖(f ∘ q.symm) i‖ ^ 2) = avg (fun i => ‖f i‖ ^ 2) := by
    unfold avg
    rw [Fintype.card_congr q]
    exact congrArg (fun a : ℝ => a / (Fintype.card ι : ℝ))
      (q.symm.sum_comp (fun i => ‖f i‖ ^ 2))
  refine ⟨V, ?_, fun t i => h.flat (p t) (q i), ?_, ?_, ?_⟩
  · intro t
    refine Eq.trans ?_ (h.size (p t))
    refine Finset.card_bij (fun i _ => q i) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · exact fun _ _ _ _ he => q.injective he
    · intro i hi
      refine ⟨q.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, q.apply_symm_apply _⟩
      simpa only [V, Matrix.submatrix_apply, q.apply_symm_apply] using
        (Finset.mem_filter.mp hi).2
  · intro f
    have row (t : Fin M) : (∑ i, ‖V t i‖ ^ 2 * f i) =
        ∑ i, ‖U (p t) i‖ ^ 2 * (f ∘ q.symm) i := by
      rw [← q.sum_comp (fun i => ‖U (p t) i‖ ^ 2 * (f ∘ q.symm) i)]
      simp [V]
    simp only [row, Fintype.card_congr p, Fintype.card_congr q]
    rw [p.sum_comp (fun t => ∑ i, ‖U t i‖ ^ 2 * (f ∘ q.symm) i), h.mean]
    exact congrArg (fun a : ℝ => a / (Fintype.card ι : ℝ)) (q.symm.sum_comp f)
  · intro f hf
    have hf' : (∑ j, (f ∘ q.symm) j) = 0 := (q.symm.sum_comp f).trans hf
    change avg (fun i => ‖((squaredModulus U).submatrix p q *ᵥ f) i‖ ^ 2) ≤
      (1 + ε) / (b : ℝ) * avg (fun i => ‖f i‖ ^ 2)
    rw [reindex_energy, ← e f]
    exact h.mixing _ hf'
  · intro f
    change avg (fun i => ‖f i‖ ^ 2) / 2 ≤ avg (fun i => ‖(U.submatrix p q *ᵥ f) i‖ ^ 2) ∧
      avg (fun i => ‖(U.submatrix p q *ᵥ f) i‖ ^ 2) ≤ 2 * avg (fun i => ‖f i‖ ^ 2)
    rw [reindex_energy, ← e f]
    exact h.signed _

end Pisier.Scalar
