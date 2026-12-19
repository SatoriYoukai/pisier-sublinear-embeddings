import Pisier.Basic

/-! Energy of the two positive Gram factors in the large-singular-value step.
The bounds are stated for sums. Both sides use the row dimension of Z. -/

noncomputable section
namespace Pisier
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {ι m n k : Type} [Fintype ι] [Fintype m] [Fintype n] [Fintype k]

-- Cancelling X in the Loewner order is justified here by the common eigenbasis.
-- A zero eigenvalue contributes zero on both sides of the desired inequality.
private theorem large_cancel [DecidableEq m] {X : Matrix m m ℂ} (hX : X.PosSemidef)
    {L : ℝ} (h : L • (X * X) ≤ X * X * X) : L • X ≤ X * X := by
  let e := hX.1.eigenvalues
  let D := diagonal (fun i => (e i : ℂ))
  let φ := Unitary.conjStarAlgAut ℝ (Matrix m m ℂ) hX.1.eigenvectorUnitary
  have hd : X = φ D := by
    simpa only [φ, D, e, Unitary.conjStarAlgAut_apply, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hX.1.spectral_theorem
  have hD : L • (D * D) ≤ D * D * D := by
    apply (OrderIsoClass.map_le_map_iff φ).mp
    simpa only [map_smul, map_mul, ← hd] using h
  have hsmall : L • D ≤ D * D := by
    simp only [D, Matrix.le_iff, diagonal_mul_diagonal, ← diagonal_smul,
      diagonal_sub, posSemidef_diagonal_iff, Pi.smul_apply, sub_nonneg,
      Complex.real_smul, ← Complex.ofReal_mul, Complex.real_le_real] at hD ⊢
    intro i
    rcases (show 0 ≤ e i from hX.eigenvalues_nonneg i).eq_or_lt with hi | hi
    · simp [← hi]
    · apply (mul_le_mul_iff_left₀ hi).mp
      rw [mul_assoc L]
      exact hD i
  have hh := (OrderIsoClass.map_le_map_iff φ).mpr hsmall
  rwa [map_smul, map_mul, ← hd] at hh

/-- The gap on AᴴA transfers to AAᴴ even if A has a kernel. -/
theorem large_gram_gap [DecidableEq m] (A : Matrix m k ℂ) {L : ℝ}
    (h : L • (Aᴴ * A) ≤ (Aᴴ * A) * (Aᴴ * A)) :
    L • (A * Aᴴ) ≤ (A * Aᴴ) * (A * Aᴴ) := by
  apply large_cancel (posSemidef_self_mul_conjTranspose A)
  rw [Matrix.le_iff]
  have hh := (Matrix.le_iff.mp h).mul_mul_conjTranspose_same A
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc] at hh ⊢
  exact hh

private theorem large_trace [DecidableEq m] {X : Matrix m m ℂ} {G : ℝ}
    (h : X ≤ G • (1 : Matrix m m ℂ)) : X.trace.re ≤ G * (Fintype.card m : ℝ) := by
  have ht := (Matrix.le_iff.mp h).trace_nonneg
  rw [trace_sub, sub_nonneg, trace_smul, trace_one] at ht
  simpa only [Complex.smul_re, smul_eq_mul, Complex.natCast_re] using (Complex.le_def.mp ht).1

private theorem large_div {L G x y : ℝ} (hL : 0 < L) (h : L * x ≤ G * y) :
    x ≤ (G / L) * y := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hL, mul_comm x]
  exact h

-- Test the bound L S ≤ G I against the individual factors and add the traces.
private theorem large_mean [DecidableEq m] (A : ι → Matrix m k ℂ) {L G : ℝ}
    (hL : 0 < L) (h : L • (∑ i, A i * (A i)ᴴ) ≤ G • (1 : Matrix m m ℂ)) :
    hs (∑ i, A i * (A i)ᴴ) ≤ (G / L) * (∑ i, A i * (A i)ᴴ).trace.re := by
  let S := ∑ i, A i * (A i)ᴴ
  have hS : Sᴴ = S := by
    simp only [S, conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose]
  have ht (Y : Matrix m k ℂ) :
      L * (Y * Yᴴ * S).trace.re ≤ G * (Y * Yᴴ).trace.re := by
    have h' : L • S ≤ G • (1 : Matrix m m ℂ) := h
    have hp := (Complex.nonneg_iff.mp
      (((Matrix.le_iff.mp h').conjTranspose_mul_mul_same Y).trace_nonneg)).1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, trace_sub, trace_smul, Complex.sub_re, Complex.smul_re,
      smul_eq_mul] at hp
    rw [trace_mul_cycle Yᴴ S Y, trace_mul_comm Yᴴ Y] at hp
    exact sub_nonneg.mp hp
  change hs S ≤ (G / L) * S.trace.re
  apply large_div hL
  rw [hs, hS]
  have hsum : S * S = ∑ i, A i * (A i)ᴴ * S :=
    Matrix.sum_mul Finset.univ (fun i => A i * (A i)ᴴ) S
  rw [hsum]
  conv_rhs => unfold S
  simp only [trace_sum, Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => ht (A i)

private theorem large_product (A : Matrix m k ℂ) (B : Matrix n k ℂ)
    (hab : Aᴴ * A = Bᴴ * B) :
    (A * Bᴴ) * (A * Bᴴ)ᴴ = (A * Aᴴ) * (A * Aᴴ) := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc Bᴴ B Aᴴ, ← hab]
  simp only [Matrix.mul_assoc]

/-- The four unnormalized energy bounds used for the overlap estimate. With N points and
G = N Γ, divide the first two bounds by N and the last two by N². -/
theorem large_energy [DecidableEq m] [DecidableEq n] [DecidableEq k]
    (A : ι → Matrix m k ℂ) (B : ι → Matrix n k ℂ) (L G : ℝ)
    (hL : 0 < L) (hG : 0 ≤ G)
    (hAB : ∀ i, (A i)ᴴ * A i = (B i)ᴴ * B i)
    (hgap : ∀ i, L • ((A i)ᴴ * A i) ≤ ((A i)ᴴ * A i) * ((A i)ᴴ * A i))
    (hleft : (∑ i, (A i * (B i)ᴴ) * (A i * (B i)ᴴ)ᴴ) ≤ G • (1 : Matrix m m ℂ))
    (hright : (∑ i, (A i * (B i)ᴴ)ᴴ * (A i * (B i)ᴴ)) ≤ G • (1 : Matrix n n ℂ)) :
    (∑ i, hs (A i * (A i)ᴴ)) ≤ G * (Fintype.card m : ℝ) ∧
    (∑ i, hs (B i * (B i)ᴴ)) ≤ G * (Fintype.card m : ℝ) ∧
    hs (∑ i, A i * (A i)ᴴ) ≤ (G / L) ^ 2 * (Fintype.card m : ℝ) ∧
    hs (∑ i, B i * (B i)ᴴ) ≤ (G / L) ^ 2 * (Fintype.card m : ℝ) := by
  let R := fun i => A i * (A i)ᴴ
  let Q := fun i => B i * (B i)ᴴ
  let Z := fun i => A i * (B i)ᴴ
  have hR (i) : Z i * (Z i)ᴴ = R i * R i := large_product _ _ (hAB i)
  have hQ (i) : (Z i)ᴴ * Z i = Q i * Q i := by
    simpa only [Z, Q, conjTranspose_mul, conjTranspose_conjTranspose] using
      large_product (B i) (A i) (hAB i).symm
  have hRS : L • (∑ i, R i) ≤ G • (1 : Matrix m m ℂ) := by
    refine le_trans ?_ hleft
    rw [Finset.smul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    change L • R i ≤ Z i * (Z i)ᴴ
    rw [hR i]
    exact large_gram_gap (A i) (hgap i)
  have hQS : L • (∑ i, Q i) ≤ G • (1 : Matrix n n ℂ) := by
    refine le_trans ?_ hright
    rw [Finset.smul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    change L • Q i ≤ (Z i)ᴴ * Z i
    rw [hQ i]
    exact large_gram_gap (B i) (by rw [← hAB i]; exact hgap i)
  have hT : (∑ i, Q i).trace = (∑ i, R i).trace := by
    rw [trace_sum, trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (B i * (B i)ᴴ).trace = (A i * (A i)ᴴ).trace
    rw [trace_mul_comm (B i), ← hAB i, trace_mul_comm (A i)ᴴ]
  have htr : (∑ i, R i).trace.re ≤ (G / L) * (Fintype.card m : ℝ) := by
    apply large_div hL
    simpa only [trace_smul, Complex.smul_re, smul_eq_mul] using large_trace hRS
  have hz : (∑ i, (Z i * (Z i)ᴴ).trace.re) ≤ G * (Fintype.card m : ℝ) := by
    simpa only [trace_sum, Complex.re_sum, Z] using large_trace hleft
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) hz
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hR i]
    simp only [R, hs, conjTranspose_mul, conjTranspose_conjTranspose]
  · refine le_trans (le_of_eq ?_) hz
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [trace_mul_comm (Z i) (Z i)ᴴ, hQ i]
    simp only [Q, hs, conjTranspose_mul, conjTranspose_conjTranspose]
  · rw [sq, mul_assoc]
    exact (large_mean A hL hRS).trans (mul_le_mul_of_nonneg_left htr (div_nonneg hG hL.le))
  · have htr' : (∑ i, Q i).trace.re ≤ (G / L) * (Fintype.card m : ℝ) := by
      rw [hT]
      exact htr
    rw [sq, mul_assoc]
    exact (large_mean B hL hQS).trans (mul_le_mul_of_nonneg_left htr' (div_nonneg hG hL.le))

end Pisier
