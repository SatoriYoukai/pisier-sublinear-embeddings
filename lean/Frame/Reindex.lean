import Frame.Statement

/-! Express the rectangular trace condition on literal finite coordinate sets. -/

namespace Pisier
open scoped Matrix ComplexOrder MatrixOrder

/-- Numbering the rows and columns preserves the same trace constant at every size. -/
theorem FlatFrame.reindex {ω ι : Type} [Fintype ω] [Fintype ι] [DecidableEq ι]
    {F : Matrix ω ι ℂ} {c : ℝ} (h : FlatFrame F c) {M k : ℕ}
    (hM : Fintype.card ω = M) (hk : Fintype.card ι = k) :
    ∃ G : Matrix (Fin M) (Fin k) ℂ, FlatFrame G c := by
  let d : ω ≃ Fin M := Fintype.equivFinOfCardEq hM
  let e : ι ≃ Fin k := Fintype.equivFinOfCardEq hk
  obtain ⟨hf, ht⟩ := h
  refine ⟨F.submatrix d.symm e.symm, ?_, ?_⟩
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hf]
    change (Fintype.card ω : ℝ) • (1 : Matrix ι ι ℂ).submatrix e.symm e.symm =
      (Fintype.card (Fin M) : ℝ) • (1 : Matrix (Fin k) (Fin k) ℂ)
    rw [Matrix.submatrix_one_equiv, Fintype.card_congr d]
  · intro m n _fm _fn _dm _dn _nm _nn Y hY hZ
    let X : ι → Matrix m n ℂ := fun i => Y (e i)
    have hl : (∑ i, X i * (X i)ᴴ) = 1 :=
      (e.sum_comp (fun j => Y j * (Y j)ᴴ)).trans hY
    have hr : (∑ i, (X i)ᴴ * X i) ≤ 1 :=
      (e.sum_comp (fun j => (Y j)ᴴ * Y j)).le.trans hZ
    have ha (p : Fin M) : act (F.submatrix d.symm e.symm) Y p = act F X (d.symm p) := by
      unfold act
      rw [← e.sum_comp (fun j => (F.submatrix d.symm e.symm) p j • Y j)]
      simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, X]
    have hs : (∑ p, nuclear (act (F.submatrix d.symm e.symm) Y p)) =
        ∑ p, nuclear (act F X p) := by
      simp only [ha]
      exact d.symm.sum_comp (fun p => nuclear (act F X p))
    rw [hs, ← Fintype.card_congr d]
    exact ht m n X hl hr

end Pisier
