import Frame.Basic

/-! Recover the frame Gram bounds from the energy inequality at scalar size. -/

noncomputable section
namespace Pisier
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {ι ω : Type} [Fintype ι] [Fintype ω]

private def singleTuple (V : Matrix ι Unit ℂ) (i : ι) : Matrix Unit Unit ℂ :=
  Matrix.of fun _ _ => V i ()

private theorem single_energy (V : Matrix ι Unit ℂ) :
    energy (singleTuple V) = (Vᴴ * V).trace.re / (Fintype.card ι : ℝ) := by
  rw [trace_mul_comm]
  change energy (singleTuple V) = hs V / _
  simp only [energy, Fintype.card_unit, Nat.cast_one, mul_one, hs_eq_sum,
    singleTuple, Matrix.of_apply, Fintype.sum_unique]

omit [Fintype ω] in
private theorem act_single (R : Matrix ω ι ℂ) (V : Matrix ι Unit ℂ) :
    act R (singleTuple V) = singleTuple (R * V) := by
  funext i
  ext a b
  simp only [act, singleTuple, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, Matrix.mul_apply]

private theorem order_of_columns {P Q : Matrix ι ι ℂ} (hp : Pᴴ = P) (hq : Qᴴ = Q)
    (h : ∀ V : Matrix ι Unit ℂ, (Vᴴ * P * V).trace.re ≤ (Vᴴ * Q * V).trace.re) :
    P ≤ Q := by
  have hM : (Q - P).IsHermitian := by rw [IsHermitian, conjTranspose_sub, hp, hq]
  apply Matrix.le_iff.mpr
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM
  intro x
  let V : Matrix ι Unit ℂ := Matrix.of fun i _ => x i
  have ht : (Vᴴ * (Q - P) * V).trace = star x ⬝ᵥ ((Q - P) *ᵥ x) := by
    rw [Matrix.mul_assoc]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, V]
  rw [← ht, Complex.nonneg_iff]
  constructor
  · rw [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Complex.sub_re, sub_nonneg]
    exact h V
  · symm
    apply Complex.conj_eq_iff_im.mp
    rw [← Complex.star_def, ← Matrix.trace_conjTranspose,
      (Matrix.isHermitian_conjTranspose_mul_mul V hM).eq]

theorem frame_gram [DecidableEq ι] (R : Matrix ω ι ℂ)
    (hω : 0 < (Fintype.card ω : ℝ)) (r : ℕ)
    (he : ∀ X : ι → Matrix Unit Unit ℂ,
      energy X / ((r : ℝ) + 1) ≤ energy (act R X) ∧
      energy (act R X) ≤ parGamma r * energy X) :
    ((Fintype.card ω : ℝ) / ((Fintype.card ι : ℝ) * ((r : ℝ) + 1))) •
        (1 : Matrix ι ι ℂ) ≤ Rᴴ * R ∧
      Rᴴ * R ≤ ((Fintype.card ω : ℝ) * parGamma r / (Fintype.card ι : ℝ)) •
        (1 : Matrix ι ι ℂ) := by
  have htest (V : Matrix ι Unit ℂ) := he (singleTuple V)
  simp only [act_single, single_energy, Matrix.conjTranspose_mul, Matrix.mul_assoc] at htest
  constructor
  · apply order_of_columns (by simp) (by simp)
    intro V
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, trace_smul,
      Complex.smul_re, smul_eq_mul]
    simp only [Matrix.mul_assoc]
    exact le_trans (le_of_eq (by rw [div_mul_eq_div_div]; ring)) ((le_div_iff₀ hω).mp (htest V).1)
  · apply order_of_columns (by simp) (by simp)
    intro V
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, trace_smul,
      Complex.smul_re, smul_eq_mul]
    simp only [Matrix.mul_assoc]
    exact ((div_le_iff₀ hω).mp (htest V).2).trans_eq (by ring)

end Pisier
