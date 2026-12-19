import Pisier.Step
import Pisier.Nearest
import Pisier.Window

/-! Nearest truncation of a rectangular matrix, split at a lower singular cutoff.
Only the row space needs to be diagonalized. -/

noncomputable section
namespace Pisier
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {m n : Type} [Fintype m] [Fintype n]

private theorem split_gram (U : Matrix m m ℂ) (R S : Matrix m n ℂ) :
    U * R * (U * S)ᴴ = U * (R * Sᴴ) * Uᴴ := by
  simp only [conjTranspose_mul, Matrix.mul_assoc]

private theorem split_mono (U : Matrix m m ℂ) {A B : Matrix m m ℂ} (h : A ≤ B) :
    U * A * Uᴴ ≤ U * B * Uᴴ := by
  have ht := (Matrix.le_iff.mp h).mul_mul_conjTranspose_same U
  rw [Matrix.mul_sub, Matrix.sub_mul] at ht
  exact Matrix.le_iff.mpr ht

variable [DecidableEq m]

private theorem split_bound (U : Matrix m m ℂ) (hU : U * Uᴴ = 1)
    {A : Matrix m m ℂ} {a : ℝ} (h : A ≤ a • (1 : Matrix m m ℂ)) :
    U * A * Uᴴ ≤ a • (1 : Matrix m m ℂ) := by
  have ht := split_mono U h
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU] at ht
  exact ht

private theorem split_hs (U : Matrix m m ℂ) (hU : Uᴴ * U = 1) (R : Matrix m n ℂ) :
    hs (U * R) = hs R := by
  rw [hs, hs, split_gram, trace_mul_cycle, hU, Matrix.one_mul]

omit [Fintype n] in
private theorem split_cancel (U : Matrix m m ℂ) (hU : Uᴴ * U = 1) (R : Matrix m n ℂ) :
    (U * R)ᴴ * (U * R) = Rᴴ * R := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U R, hU, Matrix.one_mul]

private def splitDiag (d : m → ℝ) : Matrix m m ℂ :=
  diagonal fun i => (d i : ℂ)

omit [Fintype m] in
private theorem split_adj (d : m → ℝ) : (splitDiag d)ᴴ = splitDiag d := by
  unfold splitDiag
  rw [diagonal_conjTranspose]
  apply congrArg diagonal
  funext i
  simp

private theorem split_mul (d e : m → ℝ) :
    splitDiag d * splitDiag e = splitDiag (fun i => d i * e i) := by
  simp only [splitDiag, diagonal_mul_diagonal, Complex.ofReal_mul]

omit [Fintype m] in
private theorem split_le {d e : m → ℝ} (h : ∀ i, d i ≤ e i) :
    splitDiag d ≤ splitDiag e := by
  unfold splitDiag
  rw [Matrix.le_iff, diagonal_sub, posSemidef_diagonal_iff]
  intro i
  exact sub_nonneg.mpr (Complex.real_le_real.mpr (h i))

omit [Fintype m] in
private theorem split_le_scalar {d : m → ℝ} {a : ℝ} (h : ∀ i, d i ≤ a) :
    splitDiag d ≤ a • (1 : Matrix m m ℂ) := by
  unfold splitDiag
  rw [← diagonal_one, ← diagonal_smul, Matrix.le_iff, diagonal_sub, posSemidef_diagonal_iff]
  intro i
  rw [Pi.smul_apply, Complex.real_smul, mul_one, sub_nonneg, Complex.real_le_real]
  exact h i

private theorem split_basis (X : Matrix m n ℂ) :
    ∃ (U : Matrix m m ℂ) (R : Matrix m n ℂ) (s : m → ℝ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ (∀ i, 0 ≤ s i) ∧
      R * Rᴴ = splitDiag (fun i => s i ^ 2) ∧ X = U * R := by
  let hX := isHermitian_mul_conjTranspose_self X
  let U : Matrix m m ℂ := hX.eigenvectorUnitary
  let s : m → ℝ := fun i => Real.sqrt (hX.eigenvalues i)
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have hU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hX.eigenvectorUnitary
  have hsq (i : m) : s i ^ 2 = hX.eigenvalues i :=
    Real.sq_sqrt (eigenvalues_self_mul_conjTranspose_nonneg X i)
  refine ⟨U, Uᴴ * X, s, hU, hU', fun _ => Real.sqrt_nonneg _, ?_, ?_⟩
  · rw [split_gram, conjTranspose_conjTranspose]
    simpa only [splitDiag, hsq, U, Unitary.conjStarAlgAut_star_apply,
      star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using
      hX.conjStarAlgAut_star_eigenvectorUnitary
  · rw [← Matrix.mul_assoc, hU', Matrix.one_mul]

/- In this basis the three row products have entries d²s², ds² and s². -/
private theorem split_scale (U : Matrix m m ℂ) (R : Matrix m n ℂ) (s d : m → ℝ)
    (hU : Uᴴ * U = 1) (hR : R * Rᴴ = splitDiag (fun i => s i ^ 2))
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) :
    let T := U * (splitDiag d * R)
    let X := U * R
    T * Tᴴ ≤ X * Xᴴ ∧ Tᴴ * T ≤ Xᴴ * X ∧ hs T ≤ (T * Xᴴ).trace.re ∧
      T * Tᴴ = U * splitDiag (fun i => (d i * s i) ^ 2) * Uᴴ := by
  intro T X
  have hTT : T * Tᴴ = U * splitDiag (fun i => (d i * s i) ^ 2) * Uᴴ := by
    unfold T
    rw [split_gram, split_gram, hR, split_adj, split_mul, split_mul]
    have hfun : (fun i => d i * s i ^ 2 * d i) = (fun i => (d i * s i) ^ 2) := by
      funext i
      ring
    rw [hfun]
  have hTX : T * Xᴴ = U * splitDiag (fun i => d i * s i ^ 2) * Uᴴ := by
    unfold T X
    rw [split_gram, Matrix.mul_assoc (splitDiag d) R Rᴴ, hR, split_mul]
  have hmix : T * Tᴴ ≤ T * Xᴴ := by
    rw [hTT, hTX]
    apply split_mono
    apply split_le
    intro i
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by
      rw [sq]
      exact mul_le_of_le_one_right (hd i).1 (hd i).2) (sq_nonneg _)
  refine ⟨hmix.trans ?_, ?_, ?_, hTT⟩
  · rw [hTX]
    unfold X
    rw [split_gram, hR]
    exact split_mono U (split_le fun i => mul_le_of_le_one_left (sq_nonneg _) (hd i).2)
  · have hDD : splitDiag d * splitDiag d ≤ (1 : Matrix m m ℂ) := by
      rw [split_mul]
      have h1 : (1 : Matrix m m ℂ) = splitDiag (fun _ => 1) := by
        simp only [splitDiag, Complex.ofReal_one, diagonal_one]
      rw [h1]
      exact split_le fun i => (mul_le_of_le_one_right (hd i).1 (hd i).2).trans (hd i).2
    have ht := (Matrix.le_iff.mp hDD).conjTranspose_mul_mul_same R
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one] at ht
    unfold T X
    rw [split_cancel U hU, split_cancel U hU, Matrix.le_iff, conjTranspose_mul, split_adj]
    simp only [Matrix.mul_assoc] at ht ⊢
    exact ht
  · have ht := (Matrix.le_iff.mp hmix).trace_nonneg
    rw [trace_sub, sub_nonneg] at ht
    exact (Complex.le_def.mp ht).1

private theorem split_nearest (U : Matrix m m ℂ) (R : Matrix m n ℂ) (s η ζ : m → ℝ)
    {H : ℝ} (hH : 0 ≤ H) (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    (hs0 : ∀ i, 0 ≤ s i) (hR : R * Rᴴ = splitDiag (fun i => s i ^ 2))
    (hc : ∀ i, (η i + ζ i) * s i = min (s i) H)
    (W : Matrix m n ℂ) (hW : W * Wᴴ ≤ H ^ 2 • (1 : Matrix m m ℂ)) :
    hs (U * R - (U * (splitDiag η * R) + U * (splitDiag ζ * R))) ≤ hs (U * R - W) := by
  have hw := split_bound Uᴴ (by rw [conjTranspose_conjTranspose, hU]) hW
  rw [← split_gram] at hw
  have near : hs (R - splitDiag (fun i => η i + ζ i) * R) ≤ hs (R - Uᴴ * W) :=
    nearest_rows R s (fun i => η i + ζ i) hH hs0 hR hc (Uᴴ * W) hw
  have hadd : splitDiag (fun i => η i + ζ i) = splitDiag η + splitDiag ζ := by
    simp only [splitDiag, diagonal_add, Complex.ofReal_add]
  have hUW : U * (Uᴴ * W) = W := by rw [← Matrix.mul_assoc, hU', Matrix.one_mul]
  rw [← split_hs U hU (R - splitDiag (fun i => η i + ζ i) * R),
    ← split_hs U hU (R - Uᴴ * W), Matrix.mul_sub, Matrix.mul_sub, hUW, hadd,
    Matrix.add_mul, Matrix.mul_add] at near
  exact near

/-- Truncate the singular values of X at H and split the resulting matrix as Y + Z.
Y contains the values at most L and Z contains the larger ones. Both parts separately
decrease the two Grams. The final inequality is the nearest approximation property. -/
theorem spectral_split [DecidableEq n] (X : Matrix m n ℂ) {L H : ℝ}
    (hL : 0 < L) (hH : 0 ≤ H) :
    ∃ Y Z : Matrix m n ℂ, Y * Yᴴ ≤ X * Xᴴ ∧ Yᴴ * Y ≤ Xᴴ * X ∧
      Z * Zᴴ ≤ X * Xᴴ ∧ Zᴴ * Z ≤ Xᴴ * X ∧ Y * Yᴴ ≤ L ^ 2 • (1 : Matrix m m ℂ) ∧
      hs Y ≤ (Y * Xᴴ).trace.re ∧ SpectralWindow Z L H ∧ (H ≤ L → Z = 0) ∧
      ∀ W : Matrix m n ℂ, W * Wᴴ ≤ H ^ 2 • (1 : Matrix m m ℂ) →
        hs (X - (Y + Z)) ≤ hs (X - W) := by
  obtain ⟨U, R, s, hU, hU', hs0, hR, rfl⟩ := split_basis X
  obtain ⟨η, ζ, hη, hζ, hlo, hhi, hz, hc⟩ := split_coeff s hL hH hs0
  obtain ⟨hy1, hy2, hmix, hY⟩ := split_scale U R s η hU hR hη
  obtain ⟨hz1, hz2, _, hZ⟩ := split_scale U R s ζ hU hR hζ
  refine ⟨U * (splitDiag η * R), U * (splitDiag ζ * R), hy1, hy2, hz1, hz2, ?_,
    hmix, ?_, ?_, split_nearest U R s η ζ hH hU hU' hs0 hR hc⟩
  · rw [hY]
    exact split_bound U hU' (split_le_scalar fun i =>
      pow_le_pow_left₀ (mul_nonneg (hη i).1 (hs0 i)) (hlo i) 2)
  · exact window_of_diag _ U (fun i => ζ i * s i) hL hH hU hU' hZ hhi
  · intro h
    rw [hz h]
    simp [splitDiag]

end Pisier
