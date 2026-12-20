import Transfer.Polar

/-! The nuclear norm as the largest real trace pairing with a contraction. -/

noncomputable section
namespace Pisier.Transfer
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Loewner order can be tested in trace against any positive matrix.
The two factors in the product need not commute. -/
theorem trace_mono_mul_right {X Y R : Matrix d d ℂ} (h : X ≤ Y) (hr : 0 ≤ R) :
    (X * R).trace.re ≤ (Y * R).trace.re := by
  let D := CFC.sqrt R
  have hd : Dᴴ = D := (CFC.sqrt_nonneg R).posSemidef.isHermitian.eq
  have hd2 : D * D = R := CFC.sqrt_mul_sqrt_self R hr
  have ht := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same D
  have hp := (Complex.nonneg_iff.mp ht.trace_nonneg).1
  rw [trace_mul_cycle, hd, hd2, trace_mul_comm R, Matrix.sub_mul, trace_sub, Complex.sub_re] at hp
  exact sub_nonneg.mp hp

private theorem polar_test {T A : Matrix d d ℂ} (ht : T * Tᴴ ≤ 1) (ha : 0 ≤ A) :
    (Tᴴ * A * T).trace.re ≤ A.trace.re := by
  rw [trace_mul_cycle]
  simpa only [Matrix.one_mul] using trace_mono_mul_right ht ha

-- Expand the nonnegative quadratic form on T - U with weight A.
private theorem polar_pair {T U A : Matrix d d ℂ}
    (ht : T * Tᴴ ≤ 1) (hu : U * Uᴴ ≤ 1) (ha : 0 ≤ A) :
    (Tᴴ * A * U).trace.re ≤ A.trace.re := by
  have he : (Uᴴ * A * T).trace.re = (Tᴴ * A * U).trace.re := by
    have h := trace_conjTranspose (Tᴴ * A * U)
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      ha.posSemidef.isHermitian.eq, ← Matrix.mul_assoc] at h
    rw [h, Complex.star_def, Complex.conj_re]
  have hp := (Complex.nonneg_iff.mp
    (ha.posSemidef.conjTranspose_mul_mul_same (T - U)).trace_nonneg).1
  simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub,
    Complex.sub_re, he] at hp
  linarith only [hp, polar_test ht ha, polar_test hu ha]

/-- Weak duality for the nuclear norm and the operator norm. -/
theorem trace_le_nuclear {T : Matrix d d ℂ} (ht : T * Tᴴ ≤ 1) (Y : Matrix d d ℂ) :
    (Tᴴ * Y).trace.re ≤ nuclear Y := by
  obtain ⟨U, hu, _, _, _, hY⟩ := polar_exists Y
  have h := polar_pair ht hu (CFC.sqrt_nonneg (Y * Yᴴ))
  rw [Matrix.mul_assoc, hY, ← nuclear_eq_trace_sqrt] at h
  exact h

/-- The partial isometry of X attains equality in the trace bound. -/
theorem nuclear_attained (X : Matrix d d ℂ) :
    ∃ T : Matrix d d ℂ, T * Tᴴ ≤ 1 ∧ nuclear X = (Tᴴ * X).trace.re := by
  obtain ⟨U, hu, _, _, h, _⟩ := polar_exists X
  refine ⟨U, hu, ?_⟩
  rw [nuclear_eq_trace_sqrt, trace_mul_comm Uᴴ X, h]

theorem nuclear_add (X Y : Matrix d d ℂ) :
    nuclear (X + Y) ≤ nuclear X + nuclear Y := by
  obtain ⟨T, ht, h⟩ := nuclear_attained (X + Y)
  rw [h, Matrix.mul_add, trace_add, Complex.add_re]
  exact add_le_add (trace_le_nuclear ht X) (trace_le_nuclear ht Y)

end Pisier.Transfer
