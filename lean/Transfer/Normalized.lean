import Transfer.Transpose

/-! Convert the sample average into the unweighted sum on the ambient coordinates. -/

noncomputable section
namespace Pisier.Transfer

variable {ι ω d : Type} [Fintype ι] [Fintype d] [DecidableEq d]

/-- The same scalar normalization of the frame works at every matrix size. -/
theorem normalized [Nonempty ω] [Fintype ω] {q : ℝ} (hq : 1 ≤ q)
    (F : Matrix ω ι ℂ) (X : ι → Matrix d d ℂ) :
    (∑ s, moment q (act (((Fintype.card ω : ℝ) ^ (-(1 / q : ℝ))) • F) X s)) =
      Scalar.avg (fun s => moment q (act F X s)) := by
  have hq0 := (zero_lt_one.trans_le hq).ne'
  have hw : 0 < (Fintype.card ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hs := Real.rpow_pos_of_pos hw (-(1 / q))
  have he : ((Fintype.card ω : ℝ) ^ (-(1 / q))) ^ q = (Fintype.card ω : ℝ)⁻¹ := by
    rw [← Real.rpow_mul hw.le, neg_mul, div_mul_cancel₀ _ hq0, Real.rpow_neg_one]
  simp only [act_scale, moment_scale q _ _ hs, ← Finset.mul_sum, he]
  rw [Scalar.avg, div_eq_mul_inv, mul_comm]

end Pisier.Transfer
