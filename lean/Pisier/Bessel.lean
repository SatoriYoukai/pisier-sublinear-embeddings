import Pisier.Metric

/-! The scalar mixing bounds lift to rectangular energy and both variance inequalities. -/

noncomputable section
namespace Pisier
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {ι ω m n : Type}

def scalarMix (b : ℝ) (S : ω → Finset ι) (z : ∀ t, ↥(S t) → ℂ)
    (f : ι → ℂ) (t : ω) : ℂ :=
  (Real.sqrt b)⁻¹ • ∑ i : S t, z t i * f i

variable [Fintype ι] [Fintype ω]

/-- Input and output use their respective uniform probability measures. -/
structure Bessel (b : ℝ) (S : ω → Finset ι) (z : ∀ t, ↥(S t) → ℂ) : Prop where
  bounds : ∀ f : ι → ℂ,
    (∑ i, ‖f i‖ ^ 2) / (Fintype.card ι : ℝ) / 2 ≤
      (∑ t, ‖scalarMix b S z f t‖ ^ 2) / (Fintype.card ω : ℝ) ∧
    (∑ t, ‖scalarMix b S z f t‖ ^ 2) / (Fintype.card ω : ℝ) ≤
      2 * ((∑ i, ‖f i‖ ^ 2) / (Fintype.card ι : ℝ))

variable {b : ℝ} {S : ω → Finset ι} {z : ∀ t, ↥(S t) → ℂ}

omit [Fintype ι] [Fintype ω] in
private theorem bessel_entry (X : ι → Matrix m n ℂ) (t : ω) (a : m) (c : n) :
    signedMix b S z X t a c = scalarMix b S z (fun i => X i a c) t := by
  simp only [signedMix, rawSum, scalarMix, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

variable [Fintype m] [Fintype n]

private theorem bessel_sum (X : ι → Matrix m n ℂ) :
    (∑ i, hs (X i)) = ∑ a, ∑ c, ∑ i, ‖X i a c‖ ^ 2 := by
  simp only [hs_eq_sum]
  exact (Finset.sum_comm_cycle (f := fun a c i => ‖X i a c‖ ^ 2)).symm

-- No division by the row dimension here. This also applies to the vector tests below.
private theorem bessel_hs (h : Bessel b S z) (X : ι → Matrix m n ℂ) :
    (∑ i, hs (X i)) / (Fintype.card ι : ℝ) / 2 ≤
      (∑ t, hs (signedMix b S z X t)) / (Fintype.card ω : ℝ) ∧
    (∑ t, hs (signedMix b S z X t)) / (Fintype.card ω : ℝ) ≤
      2 * ((∑ i, hs (X i)) / (Fintype.card ι : ℝ)) := by
  rw [bessel_sum X, bessel_sum (signedMix b S z X)]
  simp only [bessel_entry, Finset.sum_div, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => ?_
    simpa only [Finset.sum_div] using (h.bounds (fun i => X i a c)).1
  · refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => ?_
    simpa only [Finset.sum_div, Finset.mul_sum] using (h.bounds (fun i => X i a c)).2

theorem Bessel.lower (h : Bessel b S z) (X : ι → Matrix m n ℂ) :
    energy X / 2 ≤ energy (signedMix b S z X) := by
  unfold energy
  rw [← div_div, ← div_div, div_right_comm _ _ (2 : ℝ)]
  exact div_le_div_of_nonneg_right (bessel_hs h X).1 (Nat.cast_nonneg _)

theorem Bessel.upper_energy (h : Bessel b S z) (X : ι → Matrix m n ℂ) :
    energy (signedMix b S z X) ≤ 2 * energy X := by
  unfold energy
  rw [← div_div, ← div_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (bessel_hs h X).2 (Nat.cast_nonneg _)

theorem Bessel.upper (h : Bessel b S z) (X : ι → Matrix m n ℂ) :
    rms (signedMix b S z X) ≤ 2 * rms X := by
  apply (sq_le_sq₀ (rms_nonneg (signedMix b S z X))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (rms_nonneg X))).mp
  rw [rms_sq, mul_pow, rms_sq]
  exact (h.upper_energy X).trans (mul_le_mul_of_nonneg_right (by norm_num) (energy_nonneg X))

-- A one-column test for the Loewner bound. Its trace is the quadratic form.
private theorem bessel_form [DecidableEq m] (M : Matrix m m ℂ) (hM : Mᴴ = M) (c : ℝ) :
    M ≤ c • (1 : Matrix m m ℂ) ↔
      ∀ V : Matrix m Unit ℂ, (Vᴴ * M * V).trace.re ≤ c * (Vᴴ * V).trace.re := by
  constructor
  · intro h V
    have hp := (Complex.nonneg_iff.mp
      ((Matrix.le_iff.mp h).conjTranspose_mul_mul_same V).trace_nonneg).1
    rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul,
      sub_nonneg] at hp
  · intro h
    have hm : (c • (1 : Matrix m m ℂ) - M).IsHermitian := by
      simp only [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        star_trivial, Matrix.conjTranspose_one, hM]
    refine Matrix.le_iff.mpr (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hm ?_)
    intro x
    let V : Matrix m Unit ℂ := Matrix.of fun i _ => x i
    have he (D : Matrix m m ℂ) : (Vᴴ * D * V).trace = star x ⬝ᵥ (D *ᵥ x) := by
      rw [Matrix.mul_assoc]
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, V]
    rw [← he, Complex.nonneg_iff]
    constructor
    · rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul,
        sub_nonneg]
      exact h V
    · symm
      apply Complex.conj_eq_iff_im.mp
      rw [← Complex.star_def, ← Matrix.trace_conjTranspose,
        (Matrix.isHermitian_conjTranspose_mul_mul V hm).eq]

private theorem bessel_left (X : ι → Matrix m n ℂ) (V : Matrix m Unit ℂ) :
    (Vᴴ * (∑ i, X i * (X i)ᴴ) * V).trace.re = ∑ i, hs (Vᴴ * X i) := by
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  simp only [hs, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

private theorem bessel_right (X : ι → Matrix m n ℂ) (V : Matrix n Unit ℂ) :
    (Vᴴ * (∑ i, (X i)ᴴ * X i) * V).trace.re = ∑ i, hs (X i * V) := by
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hs, Matrix.trace_mul_comm (X i * V), Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

variable [Nonempty ι] [Nonempty ω]

private theorem bessel_weight (h : Bessel b S z) (X : ι → Matrix m n ℂ) {Γ R : ℝ}
    (hx : (∑ i, hs (X i)) ≤ (Fintype.card ι : ℝ) * Γ * R) :
    (∑ t, hs (signedMix b S z X t)) ≤ (Fintype.card ω : ℝ) * (2 * Γ) * R := by
  have hi : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw : 0 < (Fintype.card ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h₁ : (∑ i, hs (X i)) / (Fintype.card ι : ℝ) ≤ Γ * R := by
    rw [div_le_iff₀ hi]
    exact hx.trans_eq (by ring)
  have h₂ := (bessel_hs h X).2.trans (mul_le_mul_of_nonneg_left h₁ (by norm_num))
  exact ((div_le_iff₀ hw).mp h₂).trans_eq (by ring)

/-- Test the row Gram with Vᴴ X and the column Gram with X V. Both depend
linearly on X, so the same scalar coefficients apply on the two sides. -/
theorem Bessel.variance [DecidableEq m] [DecidableEq n] (h : Bessel b S z)
    (X : ι → Matrix m n ℂ) {Γ : ℝ} (hv : Variance X Γ) :
    Variance (signedMix b S z X) (2 * Γ) := by
  constructor
  · refine (bessel_form (∑ t, signedMix b S z X t * (signedMix b S z X t)ᴴ)
      (by simp [Matrix.conjTranspose_sum]) _).mpr ?_
    intro V
    have ht := (bessel_form (∑ i, X i * (X i)ᴴ)
      (by simp [Matrix.conjTranspose_sum]) _).mp hv.left V
    rw [bessel_left] at ht ⊢
    simpa only [signedMix, rawSum, Matrix.mul_smul, Matrix.mul_sum] using
      bessel_weight h (fun i => Vᴴ * X i) ht
  · refine (bessel_form (∑ t, (signedMix b S z X t)ᴴ * signedMix b S z X t)
      (by simp [Matrix.conjTranspose_sum]) _).mpr ?_
    intro V
    have ht := (bessel_form (∑ i, (X i)ᴴ * X i)
      (by simp [Matrix.conjTranspose_sum]) _).mp hv.right V
    rw [bessel_right] at ht ⊢
    simpa only [signedMix, rawSum, Matrix.smul_mul, Matrix.sum_mul] using
      bessel_weight h (fun i => X i * V) ht

end Pisier
