import Transfer.MinimumCost

/-! Passing to a common limit of the two positive factors and the contraction tuple. -/

noncomputable section
namespace Pisier.Transfer
open Matrix Filter
open scoped Topology Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι d : Type} [Fintype ι] [Fintype d] [DecidableEq d]

namespace MinAux

private theorem limit_eq {t : ℕ → ℝ} {a r : ℕ → Matrix d d ℂ} {A R : Matrix d d ℂ}
    (ht : Tendsto t atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 A)) (hr : Tendsto r atTop (𝓝 R))
    (h : ∀ n, a n * r n * a n = a n * a n - t n • (1 : Matrix d d ℂ)) :
    A * R * A = A * A := by
  have he := tendsto_nhds_unique_of_eventuallyEq ((ha.mul hr).mul ha)
    ((ha.mul ha).sub (ht.smul_const (1 : Matrix d d ℂ))) (Eventually.of_forall h)
  simpa only [zero_smul, sub_zero] using he

/-- All inequalities and equations of a smooth factorization persist in the limit.
We only use the square root of the defect after passing to the limit. -/
theorem factor_of_tendsto {Z : ι → Matrix d d ℂ} {t : ℕ → ℝ}
    {a b : ℕ → Matrix d d ℂ} {x : ℕ → ι → Matrix d d ℂ}
    {A B : Matrix d d ℂ} {X : ι → Matrix d d ℂ}
    (ht : Tendsto t atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hx : Tendsto x atTop (𝓝 X)) (h : ∀ n, Smooth Z (t n) (a n) (b n) (x n)) :
    Factor Z A B X := by
  have hr : Tendsto (fun n => row (x n)) atTop (𝓝 (row X)) :=
    (cont_row.tendsto X).comp hx
  have hc : Tendsto (fun n => col (x n)) atTop (𝓝 (col X)) :=
    (cont_col.tendsto X).comp hx
  have ha0 : 0 ≤ A := ge_of_tendsto' ha fun n => (h n).left
  have hb0 : 0 ≤ B := ge_of_tendsto' hb fun n => (h n).right
  have hr1 : row X ≤ 1 := le_of_tendsto' hr fun n => (h n).rle
  have hc1 : col X ≤ 1 := le_of_tendsto' hc fun n => (h n).cle
  refine ⟨ha0, hb0, hr1, hc1, ?_, saturate ha0 hr1 (limit_eq ht ha hr fun n => (h n).rsat),
    saturate hb0 hc1 (limit_eq ht hb hc fun n => (h n).csat)⟩
  intro i
  have hi := tendsto_pi_nhds.mp hx i
  exact tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
    ((ha.mul hi).add (hi.mul hb)) (Eventually.of_forall fun n => (h n).eqn i)

theorem compact_factors [Nonempty d] {Z : ι → Matrix d d ℂ} {t : ℕ → ℝ}
    {a b : ℕ → Matrix d d ℂ} {x : ℕ → ι → Matrix d d ℂ} {M : ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (h : ∀ n, Smooth Z (t n) (a n) (b n) (x n))
    (hm : ∀ n, (a n).trace.re + (b n).trace.re ≤ M) :
    ∃ A B X, Factor Z A B X := by
  have : ProperSpace (Matrix d d ℂ) := FiniteDimensional.proper ℂ _
  let K := Metric.closedBall (0 : Matrix d d ℂ) M
  let L := Metric.closedBall (0 : ι → Matrix d d ℂ) 1
  have hk : IsCompact K := isCompact_closedBall _ _
  have hl : IsCompact L := isCompact_closedBall _ _
  let p := fun n => (a n, b n, x n)
  have hmem (n : ℕ) : p n ∈ K ×ˢ (K ×ˢ L) := by
    have hab := (add_le_add (norm_trace (h n).left) (norm_trace (h n).right)).trans (hm n)
    have ha := (le_add_of_nonneg_right (norm_nonneg (b n))).trans hab
    have hb := (le_add_of_nonneg_left (norm_nonneg (a n))).trans hab
    have hx := tuple_unit (x n) (h n).rle
    simp only [p, K, L, Set.mem_prod, Metric.mem_closedBall, dist_zero_right]
    exact ⟨ha, hb, hx⟩
  obtain ⟨q, _, φ, hφ, hq⟩ := (hk.prod (hk.prod hl)).tendsto_subseq (x := p) hmem
  refine ⟨q.1, q.2.1, q.2.2, ?_⟩
  exact factor_of_tendsto (ht.comp hφ.tendsto_atTop)
    hq.fst_nhds hq.snd_nhds.fst_nhds hq.snd_nhds.snd_nhds
    (fun n => h (φ n))

end MinAux
open MinAux

/-- A trace-bounded smooth solution at every positive parameter up to one
gives an exact factorization, without any invertibility assumption at zero. -/
theorem smooth_limit [Nonempty d] (Z : ι → Matrix d d ℂ)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ A B X,
      Smooth Z t A B X ∧ A.trace.re + B.trace.re ≤ cost t Z 0) :
    ∃ A B X, Factor Z A B X := by
  let t (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (n : ℕ) : 0 < t n := by unfold t; positivity
  have hu (n : ℕ) : t n ≤ 1 := by
    exact (div_le_one₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
      (le_add_of_nonneg_left (Nat.cast_nonneg _))
  choose a b x hs hm using fun n => h (t n) (hp n) (hu n)
  obtain ⟨M, hM⟩ := cost_upper Z
  exact compact_factors (M := M) ht hs fun n => (hm n).trans (hM _ (hp n).le (hu n))

end Pisier.Transfer
