import Pisier.Step

/-! Splitting the singular values after clipping, and identifying the resulting spectral window. -/

namespace Pisier
open Matrix
open scoped Matrix

private theorem split_one (s : ℝ) {L H : ℝ} (hL : 0 < L) (hH : 0 ≤ H) (hs : 0 ≤ s) :
    ∃ η ζ : ℝ, (0 ≤ η ∧ η ≤ 1) ∧ (0 ≤ ζ ∧ ζ ≤ 1) ∧
      η * s ≤ L ∧ (ζ * s = 0 ∨ L ≤ ζ * s ∧ ζ * s ≤ H) ∧
      (H ≤ L → ζ = 0) ∧ (η + ζ) * s = min s H := by
  obtain ⟨a, ha, he⟩ : ∃ a : ℝ, (0 ≤ a ∧ a ≤ 1) ∧ a * s = min s H := by
    rcases hs.eq_or_lt with h | h
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [zero_mul, ← h, min_eq_left hH]⟩
    · exact ⟨min s H / s, ⟨div_nonneg (le_min hs hH) hs,
        (div_le_one₀ h).mpr (min_le_left _ _)⟩, div_mul_cancel₀ _ h.ne'⟩
  by_cases hc : min s H ≤ L
  · exact ⟨a, 0, ha, ⟨le_rfl, zero_le_one⟩, he.le.trans hc, Or.inl (zero_mul _),
      fun _ => rfl, by rw [add_zero, he]⟩
  · refine ⟨0, a, ⟨le_rfl, zero_le_one⟩, ha, ?_, Or.inr ?_, ?_, by rw [zero_add, he]⟩
    · rw [zero_mul]
      exact hL.le
    · rw [he]
      exact ⟨(lt_of_not_ge hc).le, min_le_right _ _⟩
    · exact fun h => (hc ((min_le_right s H).trans h)).elim

/-- The cutoff itself belongs to the low piece, so the high piece vanishes when H ≤ L. -/
theorem split_coeff {m : Type} (s : m → ℝ) {L H : ℝ} (hL : 0 < L) (hH : 0 ≤ H)
    (hs0 : ∀ i, 0 ≤ s i) :
    ∃ η ζ : m → ℝ, (∀ i, 0 ≤ η i ∧ η i ≤ 1) ∧ (∀ i, 0 ≤ ζ i ∧ ζ i ≤ 1) ∧
      (∀ i, η i * s i ≤ L) ∧ (∀ i, ζ i * s i = 0 ∨ L ≤ ζ i * s i ∧ ζ i * s i ≤ H) ∧
      (H ≤ L → ζ = 0) ∧ (∀ i, (η i + ζ i) * s i = min (s i) H) := by
  choose η ζ hη hζ hlow hhigh hz hsum using fun i => split_one (s i) hL hH (hs0 i)
  exact ⟨η, ζ, hη, hζ, hlow, hhigh, fun h => funext fun i => hz i h, hsum⟩

/-- Conjugacy preserves the spectrum. No ordering of the diagonal entries is required. -/
theorem window_of_diag {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    (Z : Matrix m n ℂ) (U : Matrix m m ℂ) (d : m → ℝ) {L H : ℝ}
    (hL : 0 < L) (hH : 0 ≤ H) (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    (hz : Z * Zᴴ = U * diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) * Uᴴ)
    (hd : ∀ i, d i = 0 ∨ L ≤ d i ∧ d i ≤ H) : SpectralWindow Z L H := by
  let V : (Matrix m m ℂ)ˣ := ⟨U, Uᴴ, hU', hU⟩
  let a : m → ℂ := fun j => ((d j ^ 2 : ℝ) : ℂ)
  have hspec : spectrum ℂ (Z * Zᴴ) = Set.range a := by
    rw [hz]
    exact (spectrum.units_conjugate (R := ℂ) (u := V) (a := diagonal a)).trans
      (spectrum_diagonal a)
  intro i
  let hZ := Matrix.isHermitian_mul_conjTranspose_self Z
  have hi : (hZ.eigenvalues i : ℂ) ∈ spectrum ℂ (Z * Zᴴ) := by
    rw [hZ.spectrum_eq_image_range]
    exact ⟨hZ.eigenvalues i, ⟨i, rfl⟩, rfl⟩
  rw [hspec] at hi
  obtain ⟨j, hj⟩ := hi
  have he : d j ^ 2 = hZ.eigenvalues i := Complex.ofReal_inj.mp hj
  rw [← he]
  rcases hd j with h | ⟨hl, hu⟩
  · left
    simp [h]
  · have hd0 := hL.le.trans hl
    exact Or.inr ⟨(sq_le_sq₀ hL.le hd0).mpr hl, (sq_le_sq₀ hd0 hH).mpr hu⟩

end Pisier
