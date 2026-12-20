import Transfer.ActGram
import Transfer.ProjectionRange

/-! The rectangular trace estimate on the range of a saturated projection. -/

namespace Pisier.Transfer
open scoped Matrix ComplexOrder MatrixOrder

variable {ι ω d e : Type} [Fintype d] [DecidableEq d]

private theorem projected_le_one {P : Matrix d d ℂ} (hp : Pᴴ = P) (hi : P * P = P) :
    P ≤ 1 := by
  have h := Matrix.posSemidef_self_mul_conjTranspose (1 - P)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hp, Matrix.sub_mul,
    Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hi, sub_self, sub_zero] at h
  exact Matrix.le_iff.mpr h

open scoped Matrix.Norms.L2Operator in
private theorem projected_sqrt {M : Matrix d d ℂ} (h : M ≤ 1) : CFC.sqrt M ≤ 1 :=
  (CFC.sqrt_le_sqrt _ _ h).trans_eq CFC.sqrt_one

variable [Fintype e]

omit [DecidableEq d] in
private theorem projected_gram {J : Matrix d e ℂ} {P : Matrix d d ℂ} (hJ : J * Jᴴ = P)
    (W : Matrix d d ℂ) : (Jᴴ * W)ᴴ * (Jᴴ * W) = Wᴴ * P * W := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc,
    Matrix.mul_assoc Wᴴ J Jᴴ, hJ]

variable [Fintype ι] [Fintype ω] {F : Matrix ω ι ℂ} {c : ℝ}
    {X : ι → Matrix d d ℂ} {P : Matrix d d ℂ}

-- The test tuple has row dimension equal to the rank of P, not the ambient dimension.
private theorem projected_rect [DecidableEq e] [Nonempty e] [Nonempty d]
    (hR : EquationR F c) (hc : col X ≤ 1) (hp : Pᴴ = P) (hi : P * P = P)
    (hr : row X * P = P) (J : Matrix d e ℂ) (hj : Jᴴ * J = 1) (hJ : J * Jᴴ = P) :
    c * (Fintype.card e : ℝ) ≤ Scalar.avg (fun s => nuclear (P * act F X s)) := by
  let Y := fun i => Jᴴ * X i
  have hPJ : P * J = J := by rw [← hJ, Matrix.mul_assoc, hj, Matrix.mul_one]
  have hRJ : row X * J = J := by
    calc
      _ = row X * (P * J) := by rw [hPJ]
      _ = J := by rw [← Matrix.mul_assoc, hr, hPJ]
  have hleft : (∑ i, Y i * (Y i)ᴴ) = 1 := by
    calc
      _ = Jᴴ * (row X * J) := by
        rw [row, Matrix.sum_mul, Matrix.mul_sum]
        simp only [Y, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      _ = 1 := by rw [hRJ, hj]
  have hright : (∑ i, (Y i)ᴴ * Y i) ≤ 1 := by
    refine le_trans ?_ hc
    unfold col
    refine Finset.sum_le_sum fun i _ => ?_
    have h := (Matrix.le_iff.mp (projected_le_one hp hi)).conjTranspose_mul_mul_same (X i)
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul] at h
    unfold Y
    rw [projected_gram hJ]
    exact Matrix.le_iff.mpr h
  have hact (s : ω) : act F Y s = Jᴴ * act F X s := by
    simp only [act, Y, Matrix.mul_sum, Matrix.mul_smul]
  have hg (s : ω) : (act F Y s)ᴴ * act F Y s =
      (P * act F X s)ᴴ * (P * act F X s) := by
    rw [hact, projected_gram hJ, Matrix.conjTranspose_mul, hp,
      ← Matrix.mul_assoc, Matrix.mul_assoc _ P P, hi]
  have ht := hR e d Y (by rw [hleft, CFC.sqrt_one]) (projected_sqrt hright)
  simpa only [Scalar.avg, nuclear_eq_trace_abs, ← hg] using ht

omit [DecidableEq d] in
private theorem projected_hs [DecidableEq ι] [Nonempty ω]
    (hF : Fᴴ * F = (Fintype.card ω : ℝ) • (1 : Matrix ι ι ℂ))
    (hp : Pᴴ = P) (hi : P * P = P) (hr : row X * P = P) :
    Scalar.avg (fun s => hs (P * act F X s)) = P.trace.re := by
  have hsum : (∑ s, P * act F X s * (P * act F X s)ᴴ) = (Fintype.card ω : ℝ) • P := by
    calc
      _ = P * ((∑ s, act F X s * (act F X s)ᴴ) * P) := by
        rw [Matrix.sum_mul, Matrix.mul_sum]
        simp only [Matrix.conjTranspose_mul, hp, Matrix.mul_assoc]
      _ = _ := by rw [(act_gram hF X).1, Matrix.smul_mul, hr, Matrix.mul_smul, hi]
  simp only [Scalar.avg, hs, ← Complex.re_sum, ← Matrix.trace_sum, hsum,
    Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Trace lower bound and exact mean squared Hilbert--Schmidt norm of the compression.
Rank zero does not require applying (R) at a zero-dimensional matrix size. -/
theorem projected [DecidableEq ι] [Nonempty d] [Nonempty ω]
    (hF : Fᴴ * F = (Fintype.card ω : ℝ) • (1 : Matrix ι ι ℂ)) (hR : EquationR F c)
    (hc : col X ≤ 1) (hp : Pᴴ = P) (hi : P * P = P) (hr : row X * P = P) :
    c * P.trace.re ≤ Scalar.avg (fun s => nuclear (P * act F X s)) ∧
    Scalar.avg (fun s => hs (P * act F X s)) = P.trace.re := by
  refine ⟨?_, projected_hs hF hp hi hr⟩
  obtain ⟨S, J, hj, hJ⟩ := projection_range hp hi
  have ht : P.trace.re = (Fintype.card ↥S : ℝ) := by
    rw [← hJ, Matrix.trace_mul_comm, hj, Matrix.trace_one, Complex.natCast_re]
  rw [ht]
  rcases isEmpty_or_nonempty ↥S with hS | hS
  · rw [Fintype.card_eq_zero, Nat.cast_zero, mul_zero, Scalar.avg]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => nuclear_nonneg _) (Nat.cast_nonneg _)
  · exact projected_rect hR hc hp hi hr J hj hJ

end Pisier.Transfer
