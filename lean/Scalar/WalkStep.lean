import Scalar.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp

/-! A one-step exponential estimate for bounded complex increments. -/

noncomputable section
namespace Pisier.Scalar.WalkAux
open scoped ComplexConjugate

def rate (b n : ℝ) : ℝ := 1 / (16 * (b + n))

private theorem rates {b n : ℝ} (hb : 0 < b) (hn : 0 ≤ n) :
    0 ≤ rate b (n + 1) ∧ 2 * rate b (n + 1) * n ≤ 1 ∧
    rate b (n + 1) ≤ 1 / (16 * b) ∧
    rate b (n + 1) + 4 * rate b (n + 1) ^ 2 ≤ rate b n := by
  unfold rate
  have h : 0 < b + n := by positivity
  have h' : 0 < b + (n + 1) := by positivity
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · field_simp
    linarith
  · exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · field_simp
    linarith

def slope (a x : ℝ) : ℝ := 2 * a * Real.exp (a * (x ^ 2 + 1))

private theorem majorant {b n x r : ℝ} (hb : 0 < b) (hn : 0 ≤ n)
    (hx : x ≤ n) (hr : |r| ≤ x) :
    Real.exp (rate b (n + 1) * (x ^ 2 + 1 + 2 * r)) ≤
      Real.exp (1 / (16 * b)) * Real.exp (rate b n * x ^ 2) +
        slope (rate b (n + 1)) x * r := by
  obtain ⟨ha, hsmall, hstep, hrate⟩ := rates hb hn
  let a := rate b (n + 1)
  let u := 2 * a * r
  let B := a * (x ^ 2 + 1)
  have h2 : 0 ≤ 2 * a := mul_nonneg (by norm_num) ha
  have hu : |u| ≤ 2 * a * x := by
    rw [show u = 2 * a * r from rfl, abs_mul, abs_of_nonneg h2]
    exact mul_le_mul_of_nonneg_left hr h2
  have hu1 : |u| ≤ 1 :=
    hu.trans ((mul_le_mul_of_nonneg_left hx h2).trans hsmall)
  have hu2 : u ^ 2 ≤ 4 * a ^ 2 * x ^ 2 := by
    calc
      _ = |u| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * a * x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu 2
      _ = _ := by ring
  have he : Real.exp u ≤ Real.exp (4 * a ^ 2 * x ^ 2) + u := by
    have h := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hu1)
    linarith only [h, hu2, Real.add_one_le_exp (4 * a ^ 2 * x ^ 2)]
  have hB : B + 4 * a ^ 2 * x ^ 2 ≤ 1 / (16 * b) + rate b n * x ^ 2 := by
    calc
      _ = a + (a + 4 * a ^ 2) * x ^ 2 := by unfold B; ring
      _ ≤ _ := add_le_add hstep (mul_le_mul_of_nonneg_right hrate (sq_nonneg _))
  calc
    _ = Real.exp B * Real.exp u := by
      rw [← Real.exp_add]
      exact congrArg Real.exp (by dsimp only [B, u, a]; ring)
    _ ≤ Real.exp B * (Real.exp (4 * a ^ 2 * x ^ 2) + u) :=
      mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
    _ = Real.exp (B + 4 * a ^ 2 * x ^ 2) + slope a x * r := by
      rw [mul_add, ← Real.exp_add]
      dsimp only [slope, B, u]
      ring
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact add_le_add (Real.exp_le_exp.mpr hB) le_rfl

variable {α : Type} [Fintype α] (Y : α → ℂ)

def proj (x y : ℂ) : ℝ := (y * conj x).re

theorem proj_sum (hc : (∑ a, Y a) = 0) (x : ℂ) : (∑ a, proj x (Y a)) = 0 := by
  unfold proj
  rw [← Complex.re_sum, ← Finset.sum_mul, hc, zero_mul, Complex.zero_re]

theorem square_add (x y : ℂ) (hy : ‖y‖ = 1) :
    ‖y + x‖ ^ 2 = ‖x‖ ^ 2 + 1 + 2 * proj x y := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, hy]
  unfold proj
  ring

theorem exp_add_bound {b n : ℝ} (hb : 0 < b) (hn : 0 ≤ n) (x y : ℂ)
    (hx : ‖x‖ ≤ n) (hy : ‖y‖ = 1) :
    Real.exp (rate b (n + 1) * ‖y + x‖ ^ 2) ≤
      Real.exp (1 / (16 * b)) * Real.exp (rate b n * ‖x‖ ^ 2) +
        slope (rate b (n + 1)) ‖x‖ * proj x y := by
  rw [square_add x y hy]
  apply majorant hb hn hx
  unfold proj
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj, hy, one_mul])

end Pisier.Scalar.WalkAux
