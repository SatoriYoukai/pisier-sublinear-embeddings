import Pisier.Basic

/-! Balanced rectangular factors for the large-singular-value estimate.
The common middle space is indexed by the rows, with zeros allowed on the diagonal. -/

noncomputable section
namespace Pisier
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]

private def factorsDiag (d : m → ℝ) : Matrix m m ℂ :=
  diagonal fun i => (d i : ℂ)

omit [Fintype m] in
private theorem factorsDiag_adj (d : m → ℝ) : (factorsDiag d)ᴴ = factorsDiag d := by
  unfold factorsDiag
  rw [diagonal_conjTranspose]
  apply congrArg diagonal
  funext i
  simp

private theorem factorsDiag_mul (d e : m → ℝ) :
    factorsDiag d * factorsDiag e = factorsDiag (fun i => d i * e i) := by
  simp only [factorsDiag, diagonal_mul_diagonal, Complex.ofReal_mul]

private theorem factorsDiag_sqrt (d : m → ℝ) (hd : ∀ i, 0 ≤ d i) :
    factorsDiag (fun i => Real.sqrt (d i)) * factorsDiag (fun i => Real.sqrt (d i)) =
      factorsDiag d := by
  rw [factorsDiag_mul]
  exact congrArg factorsDiag (funext fun i => Real.mul_self_sqrt (hd i))

omit [Fintype m] in
private theorem factorsDiag_smul (a : ℝ) (d : m → ℝ) :
    a • factorsDiag d = factorsDiag (fun i => a * d i) := by
  unfold factorsDiag
  rw [← diagonal_smul]
  apply congrArg diagonal
  funext i
  rw [Pi.smul_apply, Complex.real_smul, Complex.ofReal_mul]

omit [Fintype m] in
private theorem factorsDiag_le {d e : m → ℝ} (h : ∀ i, d i ≤ e i) :
    factorsDiag d ≤ factorsDiag e := by
  unfold factorsDiag
  rw [Matrix.le_iff, diagonal_sub, posSemidef_diagonal_iff]
  intro i
  exact sub_nonneg.mpr (Complex.real_le_real.mpr (h i))

/- For YYᴴ = G² take D = √G, E its diagonal pseudoinverse and B = (EY)ᴴ.
The implication T YYᴴ = 0 → T Y = 0 deals with the kernel, even for a zero matrix. -/
private theorem factors_of_diagonal (Y : Matrix m n ℂ) (s : m → ℝ)
    (hs : ∀ i, 0 ≤ s i) (hY : Y * Yᴴ = factorsDiag s * factorsDiag s) :
    ∃ (D : Matrix m m ℂ) (B : Matrix n m ℂ),
      Y = D * Bᴴ ∧ Dᴴ * D = factorsDiag s ∧ Bᴴ * B = factorsDiag s := by
  let G := factorsDiag s
  let t : m → ℝ := fun i => Real.sqrt (s i)
  let D := factorsDiag t
  let E := factorsDiag (fun i => (t i)⁻¹)
  have hD : Dᴴ = D := factorsDiag_adj _
  have hE : Eᴴ = E := factorsDiag_adj _
  have hG : Gᴴ = G := factorsDiag_adj _
  have hDD : D * D = G := factorsDiag_sqrt s hs
  have hEG : E * G = D := by
    rw [← hDD]
    unfold E D
    rw [factorsDiag_mul, factorsDiag_mul]
    apply congrArg factorsDiag
    funext i
    by_cases h : t i = 0
    · simp [h]
    · exact inv_mul_cancel_left₀ h _
  have hGE : G * E = D := by
    simpa only [conjTranspose_mul, hG, hE, hD] using
      congrArg (fun M : Matrix m m ℂ => Mᴴ) hEG
  change Y * Yᴴ = G * G at hY
  have hker : (D * E - 1) * Y = 0 := by
    apply (Matrix.mul_self_mul_conjTranspose_eq_zero Y (D * E - 1)).mp
    rw [hY, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc D E (G * G),
      ← Matrix.mul_assoc E G G, hEG, ← Matrix.mul_assoc D D G, hDD, sub_self]
  refine ⟨D, (E * Y)ᴴ, ?_, ?_, ?_⟩
  · rw [conjTranspose_conjTranspose, ← Matrix.mul_assoc]
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hker
    exact hker.symm
  · rw [hD]
    exact hDD
  · rw [conjTranspose_conjTranspose, conjTranspose_mul, hE,
      ← Matrix.mul_assoc (E * Y) Yᴴ E, Matrix.mul_assoc E Y Yᴴ, hY,
      ← Matrix.mul_assoc E G G, hEG, Matrix.mul_assoc D G E, hGE]
    exact hDD

/-- A gap in the spectrum of XXᴴ yields balanced factors whose common Gram has
nonzero spectrum in [L,H]. Both order bounds hold with no rank assumption. -/
theorem balanced_factors [DecidableEq n] (X : Matrix m n ℂ) {L H : ℝ}
    (hL : 0 < L) (hH : 0 ≤ H)
    (hgap : ∀ i, (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues i = 0 ∨
      L ^ 2 ≤ (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues i ∧
      (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues i ≤ H ^ 2) :
    ∃ (A : Matrix m m ℂ) (B : Matrix n m ℂ), X = A * Bᴴ ∧ Aᴴ * A = Bᴴ * B ∧
      Aᴴ * A ≤ H • (1 : Matrix m m ℂ) ∧ L • (Aᴴ * A) ≤ (Aᴴ * A) * (Aᴴ * A) := by
  let hX := isHermitian_mul_conjTranspose_self X
  let e := hX.eigenvalues
  let s : m → ℝ := fun i => Real.sqrt (e i)
  change ∀ i, e i = 0 ∨ L ^ 2 ≤ e i ∧ e i ≤ H ^ 2 at hgap
  have he (i : m) : 0 ≤ e i := by
    rcases hgap i with h | h
    · exact h.ge
    · exact (sq_nonneg L).trans h.1
  let U : Matrix m m ℂ := hX.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have hU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hX.eigenvectorUnitary
  let Y := Uᴴ * X
  have hY : Y * Yᴴ = factorsDiag e := by
    unfold Y
    rw [conjTranspose_mul, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc (Uᴴ * X) Xᴴ U, Matrix.mul_assoc Uᴴ X Xᴴ]
    simpa only [factorsDiag, e, U, Unitary.conjStarAlgAut_star_apply,
      star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using
      hX.conjStarAlgAut_star_eigenvectorUnitary
  obtain ⟨D, B, hDB, hD, hB⟩ := factors_of_diagonal Y s
    (fun _ => Real.sqrt_nonneg _) (hY.trans (factorsDiag_sqrt e he).symm)
  have hA : (U * D)ᴴ * (U * D) = factorsDiag s := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U D, hU, Matrix.one_mul]
    exact hD
  refine ⟨U * D, B, ?_, hA.trans hB.symm, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← hDB]
    unfold Y
    rw [← Matrix.mul_assoc, hU', Matrix.one_mul]
  · have hone : (1 : Matrix m m ℂ) = factorsDiag (fun _ => 1) := by
      simp only [factorsDiag, Complex.ofReal_one, diagonal_one]
    rw [hA, hone, factorsDiag_smul]
    apply factorsDiag_le
    intro i
    rw [mul_one]
    rcases hgap i with h | h
    · simpa [s, h] using hH
    · exact Real.sqrt_le_iff.mpr ⟨hH, h.2⟩
  · rw [hA, factorsDiag_smul, factorsDiag_mul]
    apply factorsDiag_le
    intro i
    rcases hgap i with h | h
    · simp [s, h]
    · exact mul_le_mul_of_nonneg_right ((Real.le_sqrt' hL).mpr h.1) (Real.sqrt_nonneg _)

end Pisier
