import Scalar.Rounding
import Frame.Size

/-! Size and collision estimates at the same choice of the sampling parameters. -/

noncomputable section
namespace Pisier.Scalar

private theorem row_cube_le {k r : ℕ} (hk : 0 < k) (hr : 3 ≤ r) :
    (rowSize k r : ℝ) ^ 3 ≤ 8 * (k : ℝ) := by
  have hr0 : 0 < r := by omega
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let x := (k : ℝ) ^ ((r : ℝ)⁻¹)
  have hx : 1 ≤ x := Real.one_le_rpow hk1 (by positivity)
  have hx3 : x ^ 3 ≤ (k : ℝ) := by
    have h := pow_le_pow_right₀ hx hr
    unfold x at h
    rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hr0.ne'] at h
    exact h
  calc
    _ ≤ (2 * x) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (rowSize_spec hk hr0).2.2.2 3
    _ = 8 * x ^ 3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hx3 (by norm_num)

private theorem collision_bound {k r C : ℕ} {E : ℝ} (hE : 0 < E)
    (hr : 3 ≤ r) (hk : 0 < k) (hlarge : (8 / E) ^ r ≤ (k : ℝ))
    (hC : 0 < C) (t : ℕ) :
    (rowSize k r : ℝ) ^ 2 / ((k * C ^ t : ℕ) : ℝ) ≤ E := by
  have hr0 : 0 < r := by omega
  obtain ⟨hb, _, hkr, _⟩ := rowSize_spec hk hr0
  have hb0 : 0 < (rowSize k r : ℝ) := Nat.cast_pos.mpr hb
  have hbE : 8 ≤ E * (rowSize k r : ℝ) := by
    apply (div_le_iff₀' hE).mp
    exact le_of_pow_le_pow_left₀ hr0.ne' hb0.le (hlarge.trans (by exact_mod_cast hkr))
  have hN : (k : ℝ) ≤ ((k * C ^ t : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow]
    have h1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ h1)
  apply (div_le_iff₀ ((Nat.cast_pos.mpr hk).trans_le hN)).mpr
  apply le_of_mul_le_mul_right _ hb0
  calc
    _ = (rowSize k r : ℝ) ^ 3 := by ring
    _ ≤ 8 * (k : ℝ) := row_cube_le hk hr
    _ ≤ E * (rowSize k r : ℝ) * ((k * C ^ t : ℕ) : ℝ) :=
      mul_le_mul hbE hN (Nat.cast_nonneg _) (mul_pos hE hb0).le
    _ = _ := by ring

/-- Choose one logarithmic row count for all levels, including t = 0 and t = r. -/
theorem constants {r : ℕ} (hr : 3 ≤ r) {l : ℝ} (hl : 0 < l) :
    ∃ D : ℝ, 0 < D ∧ ∃ K : ℕ, 0 < K ∧ ∀ k : ℕ, K ≤ k →
      ∃ C : ℕ, 0 < C ∧ (C : ℝ) ≤ D * Real.log (2 * (k : ℝ)) ∧
        ∀ t : ℕ, t ≤ r →
          Real.exp (-(l / 2)) ≤ 1 - (rowSize k r : ℝ) ^ 2 / ((k * C ^ t : ℕ) : ℝ) ∧
          4 * ((k * C ^ t : ℕ) : ℝ) < Real.exp (l * C / 2) := by
  obtain ⟨D, hD, K, hK, hround⟩ := rounding r hl
  let E := 1 - Real.exp (-(l / 2))
  have hE : 0 < E := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hl]))
  obtain ⟨M, hM⟩ := exists_nat_gt ((8 / E) ^ r)
  refine ⟨D, hD, max K M, hK.trans_le (le_max_left _ _), ?_⟩
  intro k hk
  obtain ⟨hKk, hMk⟩ := max_le_iff.mp hk
  obtain ⟨C, hC, hup, hcount⟩ := hround k hKk
  refine ⟨C, hC, hup, fun t ht => ⟨?_, hcount t ht⟩⟩
  have hlarge : (8 / E) ^ r ≤ (k : ℝ) := hM.le.trans (by exact_mod_cast hMk)
  have h := collision_bound hE hr (hK.trans_le hKk) hlarge hC t
  unfold E at h
  linarith only [h]

end Pisier.Scalar
