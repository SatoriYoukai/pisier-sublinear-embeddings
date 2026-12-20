import Transfer.Basic

/-! Ordinary trace as a concave functional on positive matrices. -/

noncomputable section
namespace Pisier.Transfer
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]

theorem power_eq_sum (p : ℝ) {A : Matrix d d ℂ} (ha : A.IsHermitian) :
    power p A = ∑ j, (ha.eigenvalues j) ^ p := by
  rw [power, ha.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, trace_diagonal]
  simp only [Complex.re_sum, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_re]

theorem moment_eq (q : ℝ) (D : Matrix d d ℂ) :
    moment q D = ∑ j, (singular D j) ^ q := by
  rw [moment, power_eq_sum _ (isHermitian_mul_conjTranspose_self D)]
  exact Finset.sum_congr rfl fun j _ =>
    Real.rpow_div_two_eq_sqrt q (eigenvalues_self_mul_conjTranspose_nonneg D j)

theorem power_nonneg (q : ℝ) (A : Matrix d d ℂ) (ha : 0 ≤ A) :
    0 ≤ power q A := by
  rw [power_eq_sum _ ha.posSemidef.1]
  exact Finset.sum_nonneg fun j _ => Real.rpow_nonneg (ha.posSemidef.eigenvalues_nonneg j) _

theorem moment_nonneg (q : ℝ) (D : Matrix d d ℂ) : 0 ≤ moment q D :=
  power_nonneg _ _ (posSemidef_self_mul_conjTranspose D).nonneg

theorem moment_star (q : ℝ) (D : Matrix d d ℂ) :
    moment q Dᴴ = moment q D := by
  let hs := isHermitian_conjTranspose_mul_self D
  let ht := isHermitian_mul_conjTranspose_self D
  have he := (hs.eigenvalues_eq_eigenvalues_iff ht).mpr (charpoly_mul_comm Dᴴ D)
  rw [moment, moment, conjTranspose_conjTranspose, power_eq_sum _ hs, power_eq_sum _ ht, he]

omit [DecidableEq d] in
private theorem re_trace_mono {A B : Matrix d d ℂ} (h : A ≤ B) :
    A.trace.re ≤ B.trace.re := by
  have hh := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp h).trace_nonneg)).1
  rwa [trace_sub, Complex.sub_re, sub_nonneg] at hh

open scoped Matrix.Norms.L2Operator

theorem power_mono {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    {A B : Matrix d d ℂ} (ha : 0 ≤ A) (h : A ≤ B) :
    power p A ≤ power p B := by
  have hh := re_trace_mono (CFC.rpow_le_rpow (p := p) ⟨hp.le, hp'⟩ h)
  rw [CFC.rpow_eq_cfc_real ha, CFC.rpow_eq_cfc_real (ha.trans h)] at hh
  exact hh

theorem power_concave {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ConcaveOn ℝ (Set.Ici (0 : Matrix d d ℂ)) (power p) := by
  have hc := CFC.concaveOn_rpow (A := Matrix d d ℂ) (p := p) ⟨hp, hp'⟩
  refine ⟨hc.1, ?_⟩
  intro A ha B hb a b h₁ h₂ h₃
  have ht : 0 ≤ a • A + b • B := hc.1 ha hb h₁ h₂ h₃
  have hh := re_trace_mono (hc.2 ha hb h₁ h₂ h₃)
  change (a • (A ^ p) + b • (B ^ p)).trace.re ≤ ((a • A + b • B) ^ p).trace.re at hh
  rw [CFC.rpow_eq_cfc_real (show 0 ≤ A from ha), CFC.rpow_eq_cfc_real (show 0 ≤ B from hb),
    CFC.rpow_eq_cfc_real ht, trace_add, Complex.add_re, trace_smul, trace_smul,
    Complex.smul_re, Complex.smul_re] at hh
  exact hh

end Pisier.Transfer
