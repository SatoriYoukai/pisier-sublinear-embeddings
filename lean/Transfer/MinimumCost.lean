import Transfer.MinimumBound

/-! Continuity, a uniform comparison value, and existence of regularized minimizers. -/

noncomputable section
namespace Pisier.Transfer
open Matrix
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι d : Type} [Fintype ι] [Fintype d] [DecidableEq d]

namespace MinAux

omit [DecidableEq d] in
theorem cont_row : Continuous (row : (ι → Matrix d d ℂ) → Matrix d d ℂ) := by
  unfold row
  exact continuous_finsetSum _ fun i _ =>
    (continuous_apply i).mul (continuous_apply i).matrix_conjTranspose

omit [DecidableEq d] in
theorem cont_col : Continuous (col : (ι → Matrix d d ℂ) → Matrix d d ℂ) := by
  unfold col
  refine continuous_finsetSum _ fun i _ => ?_
  have hi : Continuous (fun Z : ι → Matrix d d ℂ => Z i) := continuous_apply i
  exact hi.matrix_conjTranspose.mul hi

/-- Joint continuity along any continuous family of nonnegative parameters. -/
theorem cont_cost {T : Type} [TopologicalSpace T] (Z : ι → Matrix d d ℂ)
    {t : T → ℝ} {U : T → ι → Matrix d d ℂ} (ht : Continuous t) (hU : Continuous U)
    (hp : ∀ x, 0 ≤ t x) : Continuous (fun x => cost (t x) Z (U x)) := by
  have hs : Continuous (fun x => t x • (1 : Matrix d d ℂ)) := ht.smul continuous_const
  have hr : Continuous (fun x => row (U x) + t x • (1 : Matrix d d ℂ)) :=
    (cont_row.comp hU).add hs
  have hc : Continuous (fun x => col (Z - U x) + t x • (1 : Matrix d d ℂ)) :=
    (cont_col.comp (continuous_const.sub hU)).add hs
  have hr' : Continuous (fun x => rroot (t x) (U x)) :=
    CFC.continuousOn_sqrt.comp_continuous hr fun x => add_nonneg (row_pos _) (shift_pos (hp x))
  have hc' : Continuous (fun x => croot (t x) (Z - U x)) :=
    CFC.continuousOn_sqrt.comp_continuous hc fun x => add_nonneg (col_pos _) (shift_pos (hp x))
  exact (Complex.continuous_re.comp hr'.matrix_trace).add
    (Complex.continuous_re.comp hc'.matrix_trace)

/-- Only the fixed comparison tuple needs a bound uniform in t. -/
theorem cost_upper (Z : ι → Matrix d d ℂ) :
    ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → cost t Z 0 ≤ M := by
  have hc : Continuous (fun t : ℝ => cost (max t 0) Z 0) :=
    cont_cost Z (t := fun t : ℝ => max t 0) (U := fun _ => 0)
      (continuous_id.max continuous_const) continuous_const fun _ => le_max_right _ _
  obtain ⟨z, _, hz⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hc.continuousOn
  refine ⟨cost (max z 0) Z 0, ?_⟩
  intro t ht ht'
  have h : cost (max t 0) Z 0 ≤ cost (max z 0) Z 0 := isMaxOn_iff.mp hz t ⟨ht, ht'⟩
  rwa [max_eq_left ht] at h

end MinAux
open MinAux

/-- The cost dominates the norm of the first summand. Thus the closed ball
of radius the cost at zero contains a global minimizer. -/
theorem regular_min [Nonempty d] (Z : ι → Matrix d d ℂ) {t : ℝ} (ht : 0 < t) :
    ∃ U, ∀ V, cost t Z U ≤ cost t Z V := by
  have : ProperSpace (ι → Matrix d d ℂ) := FiniteDimensional.proper ℂ _
  have hc : Continuous (cost t Z) :=
    cont_cost Z (t := fun _ => t) (U := id) continuous_const continuous_id fun _ => ht.le
  have h0 : (0 : ι → Matrix d d ℂ) ∈ Metric.closedBall 0 (cost t Z 0) :=
    Metric.mem_closedBall_self ((norm_nonneg _).trans (cost_bound Z 0 ht.le))
  obtain ⟨U, _, hu⟩ := (isCompact_closedBall _ _).exists_isMinOn ⟨0, h0⟩ hc.continuousOn
  refine ⟨U, fun V => ?_⟩
  by_cases hv : cost t Z V ≤ cost t Z 0
  · refine isMinOn_iff.mp hu V ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (cost_bound Z V ht.le).trans hv
  · exact (isMinOn_iff.mp hu 0 h0).trans (le_of_not_ge hv)

end Pisier.Transfer
