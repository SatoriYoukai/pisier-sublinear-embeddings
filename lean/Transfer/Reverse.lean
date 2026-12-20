import Transfer.Factor
import Transfer.Crossing
import Transfer.Absorb
import Transfer.LayerCake
import Transfer.Split
import Transfer.Transpose

/-! The lower estimate. Integrate both coupled band inequalities with exponent q. -/

namespace Pisier.Transfer
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {ι ω d : Type} [Fintype ι] [DecidableEq ι] [Fintype ω] [Nonempty ω]
  [Fintype d] [DecidableEq d] [Nonempty d] {F : Matrix ω ι ℂ}

theorem coupled {Z X : ι → Matrix d d ℂ} {A B : Matrix d d ℂ} {c L q : ℝ}
    (hF : Fᴴ * F = (Fintype.card ω : ℝ) • (1 : Matrix ι ι ℂ)) (hR : EquationR F c)
    (hc : 0 < c) (hL : 1 ≤ L) (hq : 1 ≤ q) (f : Factor Z A B X) :
    (1 - 1 / L ^ q) * moment q A ≤ (4 / c^2 / L ^ q) * moment q B +
      (16 * L ^ 2 / c^2 / (c/4) ^ q) * Scalar.avg (fun s => moment q (act F Z s)) := by
  simp only [moment_eq]
  exact layer_cake (zero_lt_one.trans_le hq) (zero_lt_one.trans_le hL) (by positivity)
    (singular A) (singular B) (fun s => singular (act F Z s)) (fun _ => Real.sqrt_nonneg _)
    (fun _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _)
    (fun _ hu => crossing hF hR hc hL f hu)

theorem reverse_bound {c q : ℝ}
    (hF : Fᴴ * F = (Fintype.card ω : ℝ) • (1 : Matrix ι ι ℂ)) (hR : EquationR F c)
    (hc : 0 < c) (hc1 : c ≤ 1) (hq : 1 ≤ q) (hq2 : q < 2) (Z : ι → Matrix d d ℂ) :
    Kq q Z ≤ (2 * loss c) * (Scalar.avg (fun s => moment q (act F Z s))) ^ (1/q) := by
  have hL : 1 ≤ 16 / c^2 :=
    (one_le_div (by positivity : 0 < c^2)).mpr ((pow_le_one₀ hc.le hc1).trans (by norm_num))
  obtain ⟨A,B,X,f⟩ := factor_exists Z
  have h₁ := coupled hF hR hc hL hq f
  have h₂ := coupled hF hR hc hL hq (factor_transpose f)
  simp only [moment_transpose, act_transpose] at h₂
  have hm : 0 ≤ Scalar.avg (fun s => moment q (act F Z s)) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => moment_nonneg q _) (Nat.cast_nonneg _)
  exact (factor_Kq f q).trans
    (absorb hc hc1 hq hq2 (moment_nonneg q A) (moment_nonneg q B) hm h₁ h₂)

end Pisier.Transfer
