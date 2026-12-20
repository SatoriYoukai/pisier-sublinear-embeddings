import Transfer.Basic

/-! Integrating a finite counting inequality after the substitution v = u^q. -/

noncomputable section
namespace Pisier.Transfer
open MeasureTheory

variable {d ω : Type} [Fintype d] [Fintype ω]

private def sliceFn (x : ℝ) : ℝ → ℝ := (Set.Ioo 0 x).indicator 1

private theorem slice_integrable (x : ℝ) : Integrable (sliceFn x) := by
  unfold sliceFn
  rw [integrable_indicator_iff measurableSet_Ioo]
  exact integrableOn_const measure_Ioo_lt_top.ne

private def cake (q k : ℝ) (f : d → ℝ) (v : ℝ) : ℝ :=
  ∑ i, sliceFn (f i ^ q / k ^ q) v

private theorem cake_integrable (q k : ℝ) (f : d → ℝ) : Integrable (cake q k f) :=
  integrable_finsetSum Finset.univ
    (f := fun i => sliceFn (f i ^ q / k ^ q)) (fun _ _ => slice_integrable _)

private theorem integral_cake {q k : ℝ} (hk : 0 < k) {f : d → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (∫ v, cake q k f v) = (∑ i, f i ^ q) / k ^ q := by
  unfold cake
  rw [integral_finsetSum Finset.univ (f := fun i => sliceFn (f i ^ q / k ^ q))
    (fun _ _ => slice_integrable _), Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := div_nonneg (Real.rpow_nonneg (hf i) q) (Real.rpow_nonneg hk.le q)
  unfold sliceFn
  rw [integral_indicator_one measurableSet_Ioo, Real.volume_real_Ioo_of_le hi, sub_zero]

private theorem cake_pos {q k v : ℝ} (hq : 0 < q) (hk : 0 < k) {f : d → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hv : 0 < v) :
    cake q k f v = above f (k * v ^ q⁻¹) := by
  unfold cake above
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv' := Real.rpow_nonneg hv.le q⁻¹
  have cut : v < f i ^ q / k ^ q ↔ k * v ^ q⁻¹ < f i := by
    rw [lt_div_iff₀ (Real.rpow_pos_of_pos hk q),
      ← Real.rpow_lt_rpow_iff (mul_nonneg hk.le hv') (hf i) hq,
      Real.mul_rpow hk.le hv', Real.rpow_inv_rpow hv.le hq.ne', mul_comm v]
  simp [sliceFn, Set.indicator_apply, hv, cut]

private theorem cake_zero {v : ℝ} (hv : ¬ 0 < v) (q k : ℝ) (f : d → ℝ) :
    cake q k f v = 0 := by
  simp [cake, sliceFn, hv]

private theorem integral_cake_avg {q b : ℝ} (hb : 0 < b) {y : ω → d → ℝ}
    (hy : ∀ s i, 0 ≤ y s i) :
    (∫ v, Scalar.avg (fun s => cake q b (y s) v)) =
      Scalar.avg (fun s => ∑ i, y s i ^ q) / b ^ q := by
  unfold Scalar.avg
  rw [integral_div, integral_finsetSum Finset.univ (f := fun s => cake q b (y s))
    (fun _ _ => cake_integrable _ _ _)]
  have H : ∀ s, (∫ v, cake q b (y s) v) = (∑ i, y s i ^ q) / b ^ q :=
    fun s => integral_cake hb (hy s)
  simp_rw [H]
  rw [← Finset.sum_div, div_right_comm]

/-- Integrate the pointwise comparison of upper level counts. -/
theorem layer_cake [Nonempty ω] {q L b C R : ℝ} (hq : 0 < q) (hL : 0 < L) (hb : 0 < b)
    (a z : d → ℝ) (y : ω → d → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hz : ∀ i, 0 ≤ z i) (hy : ∀ s i, 0 ≤ y s i)
    (h : ∀ u : ℝ, 0 < u → above a u - above a (L * u) ≤
      C * above z (L * u) + R * Scalar.avg (fun s => above (y s) (b * u))) :
    (1 - 1 / L ^ q) * (∑ i, a i ^ q) ≤
      (C / L ^ q) * (∑ i, z i ^ q) + (R / b ^ q) * Scalar.avg (fun s => ∑ i, y s i ^ q) := by
  have iY : Integrable (fun v => Scalar.avg (fun s => cake q b (y s) v)) :=
    (integrable_finsetSum Finset.univ (f := fun s => cake q b (y s))
      (fun _ _ => cake_integrable _ _ _)).div_const (Fintype.card ω : ℝ)
  have iZ := (cake_integrable q L z).const_mul C
  have H : (∫ v, cake q 1 a v - cake q L a v) ≤
      ∫ v, C * cake q L z v + R * Scalar.avg (fun s => cake q b (y s) v) := by
    refine integral_mono ((cake_integrable q 1 a).sub' (cake_integrable q L a))
      (iZ.add (iY.const_mul R)) ?_
    intro v
    by_cases hv : 0 < v
    · have Y : ∀ s, cake q b (y s) v = above (y s) (b * v ^ q⁻¹) :=
        fun s => cake_pos hq hb (hy s) hv
      simpa only [Pi.add_apply, cake_pos hq zero_lt_one ha hv, one_mul,
        cake_pos hq hL ha hv, cake_pos hq hL hz hv, Y] using
        (h (v ^ q⁻¹) (Real.rpow_pos_of_pos hv _))
    · simp [cake_zero hv, Scalar.avg]
  rw [integral_sub (cake_integrable q 1 a) (cake_integrable q L a),
    integral_add iZ (iY.const_mul R), integral_const_mul, integral_const_mul,
    integral_cake zero_lt_one ha, integral_cake hL ha, integral_cake hL hz,
    integral_cake_avg hb hy, Real.one_rpow, div_one] at H
  convert H using 1 <;> ring

end Pisier.Transfer
