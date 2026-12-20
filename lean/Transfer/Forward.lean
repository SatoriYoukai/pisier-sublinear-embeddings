import Transfer.Jensen
import Transfer.ActGram

/-! A normalized frame is bounded above for the row-column decomposition norm. -/

noncomputable section
namespace Pisier.Transfer
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {ι ω d : Type} [Fintype ι] [DecidableEq ι] [Fintype ω] [Nonempty ω]
  [Fintype d] [DecidableEq d] {F : Matrix ω ι ℂ}

private theorem forward_split (hF : Fᴴ * F = (Fintype.card ω : ℝ) • (1 : Matrix ι ι ℂ))
    {q : ℝ} (hq : 1 ≤ q) (hq2 : q < 2) (V W : ι → Matrix d d ℂ) :
    Scalar.avg (fun s => moment q (act F (V + W) s)) ≤
      (2 : ℝ) ^ q * (power (q / 2) (row V) + power (q / 2) (col W)) := by
  have hr : 0 ≤ row V :=
    Finset.sum_nonneg fun i _ => (posSemidef_self_mul_conjTranspose (V i)).nonneg
  have hc : 0 ≤ col W :=
    Finset.sum_nonneg fun i _ => (posSemidef_conjTranspose_mul_self (W i)).nonneg
  have hv := moment_jensen hq hq2 (act F V) hr (act_gram hF V).1
  have hw : Scalar.avg (fun s => moment q (act F W s)) ≤ power (q / 2) (col W) := by
    have h := moment_jensen hq hq2 (fun s => (act F W s)ᴴ) hc (by
      simpa only [conjTranspose_conjTranspose] using (act_gram hF W).2)
    simpa only [moment_star] using h
  have hadd (s : ω) : act F (V + W) s = act F V s + act F W s := by
    simp only [act, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  calc
    _ ≤ Scalar.avg (fun s =>
        (2 : ℝ) ^ q * (moment q (act F V s) + moment q (act F W s))) := by
      unfold Scalar.avg
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      refine Finset.sum_le_sum fun s _ => ?_
      rw [hadd]
      exact moment_add hq hq2 _ _
    _ = (2 : ℝ) ^ q * (Scalar.avg (fun s => moment q (act F V s)) +
        Scalar.avg (fun s => moment q (act F W s))) := by
      unfold Scalar.avg
      rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_div_assoc, add_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hv hw) (by positivity)

private theorem forward_root {q a b c : ℝ} (hq : 1 ≤ q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a ≤ (2 : ℝ) ^ q * (b + c)) :
    a ^ (1 / q) ≤ 2 * (b ^ (1 / q) + c ^ (1 / q)) := by
  have hq0 := zero_lt_one.trans_le hq
  have hp : 0 ≤ 1 / q := by positivity
  have hp' : 1 / q ≤ 1 := (div_le_iff₀ hq0).mpr (by simpa using hq)
  have htwo : ((2 : ℝ) ^ q) ^ (1 / q) = 2 := by
    rw [one_div, Real.rpow_rpow_inv (by norm_num) hq0.ne']
  refine (Real.rpow_le_rpow ha h hp).trans ?_
  rw [Real.mul_rpow (by positivity) (add_nonneg hb hc), htwo]
  exact mul_le_mul_of_nonneg_left (Real.rpow_add_le_add_rpow hb hc hp hp') (by norm_num)

/-- The lower envelope over decompositions needs no minimizer. -/
theorem forward (hF : Fᴴ * F = (Fintype.card ω : ℝ) • (1 : Matrix ι ι ℂ))
    {q : ℝ} (hq : 1 ≤ q) (hq2 : q < 2) (Z : ι → Matrix d d ℂ) :
    (Scalar.avg (fun s => moment q (act F Z s))) ^ (1 / q) ≤ 2 * Kq q Z := by
  have hp : 0 ≤ Scalar.avg (fun s => moment q (act F Z s)) :=
    div_nonneg (Finset.sum_nonneg fun s _ => moment_nonneg q (act F Z s)) (Nat.cast_nonneg _)
  apply (div_le_iff₀' (show (0 : ℝ) < 2 by norm_num)).mp
  unfold Kq
  refine le_ciInf fun V => ?_
  apply (div_le_iff₀' (show (0 : ℝ) < 2 by norm_num)).mpr
  have h := forward_split hF hq hq2 V (Z - V)
  rw [show V + (Z - V) = Z by abel] at h
  exact forward_root hq hp
    (power_nonneg (q / 2) (row V) (Finset.sum_nonneg fun i _ =>
      (posSemidef_self_mul_conjTranspose (V i)).nonneg))
    (power_nonneg (q / 2) (col (Z - V)) (Finset.sum_nonneg fun i _ =>
      (posSemidef_conjTranspose_mul_self ((Z - V) i)).nonneg)) h

end Pisier.Transfer
