import Transfer.Compression
import Transfer.Projected

/-! Averaged band counts, with the same array at every level. -/

namespace Pisier.Transfer
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {ι d ω : Type} [Fintype ι] [Fintype d] [DecidableEq d]
    {F : Matrix ω ι ℂ} {X Z : ι → Matrix d d ℂ} {A B : Matrix d d ℂ}

private theorem compress_act (f : Factor Z A B X) {P Q : Matrix d d ℂ}
    {u v : ℝ} (hp : Band A P u v) (hq : Band B Q 0 v) (s : ω) :
    P * act F Z s * Q = A * (P * act F X s * Q) + P * act F X s * Q * B := by
  have ht : act F Z s = A * act F X s + act F X s * B := by
    simp only [act, f.eqn, smul_add, Finset.sum_add_distrib, Matrix.mul_sum,
      Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [ht, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc P A, ← hp.comm]
  simp only [Matrix.mul_assoc, hq.comm]

variable [Fintype ω] [Nonempty ω] [Nonempty d] [DecidableEq ι]

theorem crossing {c L u : ℝ}
    (hF : Fᴴ * F = (Fintype.card ω : ℝ) • (1 : Matrix ι ι ℂ)) (hR : EquationR F c)
    (hc : 0 < c) (hL : 1 ≤ L) (f : Factor Z A B X) (hu : 0 < u) :
    above (singular A) u - above (singular A) (L * u) ≤
      4 / c^2 * above (singular B) (L * u) +
      (16 * L^2 / c^2) * Scalar.avg (fun s => count (act F Z s) (c / 4 * u)) := by
  have huv := le_mul_of_one_le_left hu.le hL
  obtain ⟨P,Q,hp,hq,hr,hl,hh⟩ := bands f.left f.right f.rsat hu huv
  obtain ⟨hn,he⟩ := projected hF hR f.cle hp.adj hp.idem hr
  rw [← hl, ← hh]
  apply level_average hc _ _ _ hn he
  intro s
  exact compression hc hu huv f.left f.right hp hq
    (by rw [← Matrix.mul_assoc, hp.idem]) (compress_act f hp hq s)

end Pisier.Transfer
