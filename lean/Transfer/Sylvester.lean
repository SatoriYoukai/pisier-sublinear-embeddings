import Transfer.TraceDual

/-! A lower bound on a Sylvester sum from one spectral support condition. -/

noncomputable section
namespace Pisier.Transfer
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]

/-- On the left spectral band P of A, the nuclear norm of AW + WB
is at least u times that of W. The polar factor of W tests the sum:
the left term pays for u, and the right term has nonnegative real trace. -/
theorem nuclear_sylvester {A B P W : Matrix d d ℂ} {u : ℝ}
    (hb : 0 ≤ B)
    (hl : u • P ≤ A * P) (hw : P * W = W) :
    u * nuclear W ≤ nuclear (A * W + W * B) := by
  obtain ⟨U, hu, _, hur, hul, _⟩ := polar_exists W
  let D := CFC.sqrt (W * Wᴴ)
  have hd : 0 ≤ D := CFC.sqrt_nonneg _
  have hwu : W * Uᴴ = D := hul
  have hpd : P * D = D := by
    rw [← hwu, ← Matrix.mul_assoc, hw]
  have hleft : u * D.trace.re ≤ (A * D).trace.re := by
    have h := trace_mono_mul_right hl hd
    rw [Matrix.smul_mul, hpd, trace_smul, Complex.smul_re, smul_eq_mul,
      Matrix.mul_assoc, hpd] at h
    exact h
  have hright : 0 ≤ (Uᴴ * W * B).trace.re := by
    rw [hur]
    have h := trace_mono_mul_right (CFC.sqrt_nonneg (Wᴴ * W)) hb
    simpa only [Matrix.zero_mul, trace_zero, Complex.zero_re] using h
  calc
    u * nuclear W = u * D.trace.re := by rw [nuclear_eq_trace_sqrt]
    _ ≤ (A * D).trace.re + (Uᴴ * W * B).trace.re :=
      le_add_of_le_of_nonneg hleft hright
    _ = (Uᴴ * (A * W + W * B)).trace.re := by
      rw [Matrix.mul_add, trace_add, Complex.add_re, trace_mul_comm Uᴴ (A * W),
        Matrix.mul_assoc A W Uᴴ, hwu, Matrix.mul_assoc Uᴴ W B]
    _ ≤ nuclear (A * W + W * B) := trace_le_nuclear hu _

end Pisier.Transfer
