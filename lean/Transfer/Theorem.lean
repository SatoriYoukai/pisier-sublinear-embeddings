import Transfer.Dimension
import Transfer.Forward
import Transfer.Reverse
import Transfer.Normalized

/-! Sublinear dimension at every size, with one frame for all q and all matrix levels. -/

namespace Pisier.Transfer
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

/-- Matrix coefficients transform by the same complex linear map. -/
theorem act_entry {ι ω d : Type} [Fintype ι] (T : Matrix ω ι ℂ)
    (X : ι → Matrix d d ℂ) (s : ω) (a b : d) :
    act T X s a b = T.mulVecLin (fun i => X i a b) s := by
  simp only [act, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVecLin_apply,
    Matrix.mulVec, dotProduct]

theorem image_dimension {n k : ℕ} (hn : 0 < n) {F : Matrix (Fin n) (Fin k) ℂ}
    (hF : Fᴴ * F = (n : ℝ) • (1 : Matrix (Fin k) (Fin k) ℂ)) {a : ℝ} (ha : 0 < a) :
    Function.Injective (a • F).mulVecLin ∧
      Module.finrank ℂ (LinearMap.range (a • F).mulVecLin) = k := by
  have hinj : Function.Injective (a • F).mulVecLin := by
    intro x y h
    rw [mulVecLin_apply, mulVecLin_apply, Matrix.smul_mulVec, Matrix.smul_mulVec] at h
    have h' := congrArg (fun z => Fᴴ *ᵥ z) (smul_right_injective (Fin n → ℂ) ha.ne' h)
    change Fᴴ *ᵥ (F *ᵥ x) = Fᴴ *ᵥ (F *ᵥ y) at h'
    rw [mulVec_mulVec, mulVec_mulVec, hF, Matrix.smul_mulVec, Matrix.smul_mulVec,
      one_mulVec, one_mulVec] at h'
    exact smul_right_injective (Fin k → ℂ) (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne' h'
  exact ⟨hinj, by rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]⟩

/-- A single unscaled frame at each n. Only the common scalar depends on q.
The target uses ordinary trace and counting measure. -/
theorem sublinear_embedding {α : ℝ} (ha : 0 < α) (hb : α < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n →
      let k := ⌊(n : ℝ) ^ α⌋₊
      0 < k ∧ k ≤ n ∧ ∃ F : Matrix (Fin n) (Fin k) ℂ,
        Fᴴ * F = (n : ℝ) • (1 : Matrix (Fin k) (Fin k) ℂ) ∧
        ∀ q : ℝ, 1 ≤ q → q < 2 →
          let T := ((n : ℝ) ^ (-(1 / q : ℝ))) • F
          Function.Injective T.mulVecLin ∧ Module.finrank ℂ (LinearMap.range T.mulVecLin) = k ∧
          ∀ (d : Type) [Fintype d] [DecidableEq d] [Nonempty d] (X : Fin k → Matrix d d ℂ),
            let N := (∑ s, moment q (act T X s)) ^ (1 / q)
            Kq q X ≤ C * N ∧ N ≤ 2 * Kq q X := by
  obtain ⟨c,hc,hc1,H⟩ := dimension ha hb
  refine ⟨2 * loss c, by linarith only [loss_ge_one hc hc1], ?_⟩
  intro n hn
  let k := ⌊(n : ℝ) ^ α⌋₊
  obtain ⟨hk,hkn⟩ := floor_width ha hb hn
  obtain ⟨F,hF,hR⟩ := H n hn
  refine ⟨hk,hkn,F,hF,?_⟩
  intro q hq hq2
  have hi := image_dimension hn hF (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) (-(1 / q)))
  refine ⟨hi.1, hi.2, ?_⟩
  intro d _ _ _ X
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hg : Fᴴ * F = (Fintype.card (Fin n) : ℝ) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
    rw [Fintype.card_fin]; exact hF
  have hN := normalized hq F X
  rw [Fintype.card_fin] at hN
  dsimp only
  rw [hN]
  exact ⟨reverse_bound hg hR hc hc1 hq hq2 X, forward hg hq hq2 X⟩

end Pisier.Transfer
