import Pisier.Clip
import Pisier.Factors
import Pisier.Incidence
import Pisier.Large
import Mathlib.Tactic.Choose

/-! One step of the sparse mixing argument for large singular values. -/

noncomputable section
namespace Pisier
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {ι ω m n : Type} [Fintype ι] [Fintype ω] [Fintype m] [Fintype n]
    [Nonempty ι] [DecidableEq ι] [DecidableEq m] [DecidableEq n]

/-- The zero eigenspace is allowed, with no restriction on its multiplicity. -/
def SpectralWindow (X : Matrix m n ℂ) (L H : ℝ) : Prop :=
  ∀ i, (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues i = 0 ∨
    L ^ 2 ≤ (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues i ∧
    (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues i ≤ H ^ 2

/-- The two variance bounds use the same (unnormalized) scale. -/
structure Variance (X : ι → Matrix m n ℂ) (Γ : ℝ) : Prop where
  left : (∑ i, X i * (X i)ᴴ) ≤ ((Fintype.card ι : ℝ) * Γ) • (1 : Matrix m m ℂ)
  right : (∑ i, (X i)ᴴ * X i) ≤ ((Fintype.card ι : ℝ) * Γ) • (1 : Matrix n n ℂ)

def rawSum (S : ω → Finset ι) (z : ∀ t, ↥(S t) → ℂ)
    (X : ι → Matrix m n ℂ) (t : ω) : Matrix m n ℂ :=
  ∑ i : S t, z t i • X i

def signedMix (b : ℝ) (S : ω → Finset ι) (z : ∀ t, ↥(S t) → ℂ)
    (X : ι → Matrix m n ℂ) (t : ω) : Matrix m n ℂ :=
  (Real.sqrt b)⁻¹ • rawSum S z X t

variable {b d ε Γ L H : ℝ}

/-- The counting-measure version before division by the square root of the row size. -/
theorem raw_step (S : ω → Finset ι) (s : Incidence S b d ε)
    (z : ∀ t, ↥(S t) → ℂ) (hz : ∀ t i, ‖z t i‖ = 1)
    (X : ι → Matrix m n ℂ) (hΓ : 0 ≤ Γ) (hL : 0 < L) (hH : 0 ≤ H)
    (hv : Variance X Γ) (hw : ∀ i, SpectralWindow (X i) L H) :
    ∃ W : ω → Matrix m n ℂ,
      (∀ t, W t * (W t)ᴴ ≤ (4 * H ^ 2) • (1 : Matrix m m ℂ)) ∧
      (∑ t, hs (rawSum S z X t - W t)) ≤
        b * (4 * (Fintype.card ω : ℝ) * (Fintype.card m : ℝ) *
          (ε * Γ + b * (Γ / L) ^ 2)) := by
  choose A B hx heq ha hgap using fun i => balanced_factors (X i) hL hH (hw i)
  have hb (i : ι) : (B i)ᴴ * B i ≤ H • (1 : Matrix m m ℂ) := by
    rw [← heq i]
    exact ha i
  obtain ⟨ta, tb, ra, rb⟩ := large_energy A B L ((Fintype.card ι : ℝ) * Γ)
    hL (mul_nonneg (Nat.cast_nonneg _) hΓ) heq hgap
    (by simpa only [← hx] using hv.left) (by simpa only [← hx] using hv.right)
  have hscale : ((Fintype.card ι : ℝ) * Γ / L) ^ 2 * (Fintype.card m : ℝ) =
      (Fintype.card ι : ℝ) ^ 2 * ((Γ / L) ^ 2 * (Fintype.card m : ℝ)) := by ring
  rw [hscale] at ra rb
  rw [mul_assoc] at ta tb
  have ca := s.overlap (fun i => A i * (A i)ᴴ)
    (by intro i; rw [conjTranspose_mul, conjTranspose_conjTranspose]) _ _ ta ra
  have cb := s.overlap (fun i => B i * (B i)ᴴ)
    (by intro i; rw [conjTranspose_mul, conjTranspose_conjTranspose]) _ _ tb rb
  choose W hW herr using fun t => clip_sum (fun i : S t => A i) (fun i : S t => B i)
    (z t) (hz t) H (fun i => ha i) (fun i => hb i)
  refine ⟨W, hW, ?_⟩
  simp only [rawSum, hx]
  refine (Finset.sum_le_sum (fun t _ => herr t)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add ca cb) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  ring

omit [DecidableEq m] [DecidableEq n] in
theorem hs_real_smul (c : ℝ) (X : Matrix m n ℂ) : hs (c • X) = c ^ 2 * hs X := by
  rw [hs, hs, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, Complex.smul_re, Complex.smul_re,
    smul_eq_mul, smul_eq_mul, sq, mul_assoc]

/-- The upper singular cutoff drops from H to 2H/√b. The last inequality is
the unnormalized sum form of a mean-square bound with trace divided by card m. -/
theorem sparse_step (S : ω → Finset ι) (s : Incidence S b d ε)
    (z : ∀ t, ↥(S t) → ℂ) (hz : ∀ t i, ‖z t i‖ = 1)
    (X : ι → Matrix m n ℂ) (hΓ : 0 ≤ Γ) (hL : 0 < L) (hH : 0 ≤ H)
    (hv : Variance X Γ) (hw : ∀ i, SpectralWindow (X i) L H) :
    ∃ W : ω → Matrix m n ℂ,
      (∀ t, W t * (W t)ᴴ ≤ (4 * H ^ 2 / b) • (1 : Matrix m m ℂ)) ∧
      (∑ t, hs (signedMix b S z X t - W t)) ≤
        4 * (Fintype.card ω : ℝ) * (Fintype.card m : ℝ) * (ε * Γ + b * (Γ / L) ^ 2) := by
  obtain ⟨U, hu, he⟩ := raw_step S s z hz X hΓ hL hH hv hw
  have hb := s.row_pos
  have hsq : ((Real.sqrt b)⁻¹) ^ 2 = b⁻¹ := by rw [inv_pow, Real.sq_sqrt hb.le]
  refine ⟨fun t => (Real.sqrt b)⁻¹ • U t, ?_, ?_⟩
  · intro t
    have h := (Matrix.le_iff.mp (hu t)).smul (inv_nonneg.mpr hb.le)
    rw [smul_sub, smul_smul, mul_comm b⁻¹, ← div_eq_mul_inv] at h
    rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← sq, hsq]
    exact Matrix.le_iff.mpr h
  · simp only [signedMix, ← smul_sub, hs_real_smul, hsq]
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hb.le)).trans_eq
      (inv_mul_cancel_left₀ hb.ne' _)

end Pisier
