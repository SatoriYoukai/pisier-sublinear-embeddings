import Transfer.Basic

/-! Real trace pairings against the left absolute value of a matrix. -/

noncomputable section
namespace Pisier.Transfer
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]

omit [DecidableEq d] in
theorem count_hs_projection {P : Matrix d d ℂ} (hp : Pᴴ = P) (hi : P * P = P) :
    hs P = P.trace.re := by
  rw [hs, hp, hi]

omit [DecidableEq d] in
private theorem count_pairing (A B : Matrix d d ℂ) :
    (A * Bᴴ).trace.re ≤ Real.sqrt (hs B * hs A) := by
  apply Real.le_sqrt_of_sq_le
  simpa using hs_cauchy_sum (fun _ : Unit => A) (fun _ => B)

-- S = √(XXᴴ) has the same left support and the same left Gram as X.
private theorem count_sqrt_support {P X S : Matrix d d ℂ}
    (hsq : S * Sᴴ = X * Xᴴ) (hx : P * X = X) : P * S = S := by
  have h : (P - 1) * S = 0 := by
    rw [← Matrix.mul_self_mul_conjTranspose_eq_zero, hsq,
      Matrix.mul_self_mul_conjTranspose_eq_zero, Matrix.sub_mul, Matrix.one_mul, hx, sub_self]
  rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h

/-- Split the trace against E and 1−E. In the second term use the original
support P. There is no need to compare E and P in the Loewner order. -/
theorem count_trace_parts {P X : Matrix d d ℂ} (hp : Pᴴ = P) (hx : P * X = X)
    (E : Matrix d d ℂ) :
    nuclear X ≤ Real.sqrt (hs E * hs X) + Real.sqrt (hs P * hs ((1 - E) * X)) := by
  let S := CFC.sqrt (X * Xᴴ)
  have hs0 : 0 ≤ S := CFC.sqrt_nonneg _
  have hS : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp hs0).1.eq
  have hsq : S * Sᴴ = X * Xᴴ := by
    rw [hS]
    exact CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose X).nonneg
  have hSP : S * P = S := by
    simpa only [conjTranspose_mul, hp, hS] using
      congrArg Matrix.conjTranspose (count_sqrt_support hsq hx)
  have he : hs S = hs X := by rw [hs, hs, hsq]
  have he' (A : Matrix d d ℂ) : hs (A * S) = hs (A * X) := by
    rw [hs, hs, conjTranspose_mul, conjTranspose_mul,
      ← Matrix.mul_assoc (A * S) Sᴴ Aᴴ, Matrix.mul_assoc A S Sᴴ, hsq,
      ← Matrix.mul_assoc (A * X) Xᴴ Aᴴ, Matrix.mul_assoc A X Xᴴ]
  have h₁ := count_pairing E S
  rw [hS, he, mul_comm (hs X)] at h₁
  have h₂ := count_pairing ((1 - E) * S) P
  rw [hp, Matrix.mul_assoc, hSP, he'] at h₂
  rw [nuclear_eq_trace_sqrt]
  change S.trace.re ≤ _
  refine le_trans (le_of_eq ?_) (add_le_add h₁ h₂)
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re]
  ring

/-- A right projection bounds the nuclear norm by its square-root rank
times the Hilbert--Schmidt norm. -/
theorem nuclear_project {P X : Matrix d d ℂ} (hp : Pᴴ = P) (hi : P * P = P)
    (hx : X * P = X) : nuclear X ≤ Real.sqrt (P.trace.re * hs X) := by
  have hleft : P * Xᴴ = Xᴴ := by
    simpa only [conjTranspose_mul, hp] using congrArg Matrix.conjTranspose hx
  have hadj : nuclear Xᴴ = nuclear X := by
    rw [nuclear_eq_trace_sqrt, conjTranspose_conjTranspose, nuclear_eq_trace_abs X]
  have hzero : hs (0 : Matrix d d ℂ) = 0 := by simp [hs]
  have h := count_trace_parts hp hleft (0 : Matrix d d ℂ)
  rw [hadj, hzero, zero_mul, Real.sqrt_zero, zero_add, sub_zero, Matrix.one_mul,
    hs_adj, count_hs_projection hp hi] at h
  exact h

end Pisier.Transfer
