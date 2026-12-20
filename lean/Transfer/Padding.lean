import Transfer.Coordinate

/-! Replicate a frame and fill the remainder with zero rows. -/

noncomputable section
namespace Pisier.Transfer
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {n M k a r : ℕ}

private def padRows (e : Fin n ≃ (Fin a × Fin M) ⊕ Fin r)
    (F : Matrix (Fin M) (Fin k) ℂ) : Matrix (Fin n) (Fin k) ℂ :=
  Matrix.of fun p => Sum.elim (fun j : Fin a × Fin M => F j.2)
    (fun _ : Fin r => 0) (e p)

-- Apply the same counting identity to Gram entries and to nuclear norms.
private theorem padRows_sum (e : Fin n ≃ (Fin a × Fin M) ⊕ Fin r)
    (F : Matrix (Fin M) (Fin k) ℂ) {A : Type} [AddCommMonoid A]
    (f : (Fin k → ℂ) → A) (hf : f 0 = 0) :
    (∑ p, f (padRows e F p)) = a • ∑ j, f (F j) := by
  let v : (Fin a × Fin M) ⊕ Fin r → Fin k → ℂ :=
    Sum.elim (fun j => F j.2) (fun _ => 0)
  change (∑ p, f (v (e p))) = _
  rw [e.sum_comp (fun x => f (v x)), Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [v, Sum.elim_inl, Sum.elim_inr, hf, Finset.sum_const_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]

private theorem padRows_gram (e : Fin n ≃ (Fin a × Fin M) ⊕ Fin r)
    (F : Matrix (Fin M) (Fin k) ℂ) :
    (padRows e F)ᴴ * padRows e F = (a : ℝ) • (Fᴴ * F) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Nat.cast_smul_eq_nsmul]
  exact padRows_sum e F (fun x => star (x i) * x j) (by simp)

private theorem padRows_trace (e : Fin n ≃ (Fin a × Fin M) ⊕ Fin r)
    (F : Matrix (Fin M) (Fin k) ℂ) {d b : Type} [Fintype d] [Fintype b]
    [DecidableEq d] (X : Fin k → Matrix d b ℂ) :
    (∑ p, nuclear (act (padRows e F) X p)) = (a : ℝ) * ∑ j, nuclear (act F X j) := by
  let f : (Fin k → ℂ) → ℝ := fun x => nuclear (∑ i, x i • X i)
  have hzero : f 0 = 0 := by simp [f, nuclear_eq_trace_sqrt]
  simpa only [f, act, nsmul_eq_mul] using padRows_sum e F f hzero

private theorem pad_bound {a M n c d x : ℝ}
    (hc : 0 < c) (hd : 0 ≤ d) (ha : 0 < a) (hm : 0 < M)
    (hlo : a * M ≤ n) (hhi : n ≤ 2 * (a * M)) (h : c * d ≤ x / M) :
    c / 2 * d ≤ Real.sqrt (n / (a * M)) * (a * x) / n := by
  have hu := (le_div_iff₀ hm).mp h
  have hx : 0 ≤ x := (mul_nonneg (mul_nonneg hc.le hd) hm.le).trans hu
  have ht := Real.one_le_sqrt.mpr ((one_le_div (mul_pos ha hm)).mpr hlo)
  rw [le_div_iff₀ ((mul_pos ha hm).trans_le hlo)]
  calc
    _ ≤ c / 2 * d * (2 * (a * M)) := mul_le_mul_of_nonneg_left hhi (by positivity)
    _ = a * (c * d * M) := by ring
    _ ≤ a * x := mul_le_mul_of_nonneg_left hu ha.le
    _ ≤ _ := le_mul_of_one_le_left (mul_nonneg ha.le hx) ht

/-- Padding preserves Parseval normalization and loses at most a factor two
in the trace lower bound. This uses (R) directly at every rectangular size. -/
theorem pad {c : ℝ} (hc : 0 < c) (hm : 0 < M) (hmn : M ≤ n)
    (F : Matrix (Fin M) (Fin k) ℂ)
    (hf : Fᴴ * F = (M : ℝ) • (1 : Matrix (Fin k) (Fin k) ℂ)) (hr : EquationR F c) :
    ∃ G : Matrix (Fin n) (Fin k) ℂ,
      Gᴴ * G = (n : ℝ) • (1 : Matrix (Fin k) (Fin k) ℂ) ∧ EquationR G (c / 2) := by
  let a := n / M
  have ha : 0 < a := Nat.div_pos hmn hm
  have he : a * M + n % M = n := Nat.div_add_mod' n M
  let e : Fin n ≃ (Fin a × Fin M) ⊕ Fin (n % M) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      exact he.symm)
  have hhi : n ≤ 2 * (a * M) := by
    rw [two_mul]
    exact he.symm.le.trans (Nat.add_le_add le_rfl
      ((Nat.mod_lt n hm).le.trans (Nat.le_mul_of_pos_left _ ha)))
  have ha' : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
  have hm' : 0 < (M : ℝ) := Nat.cast_pos.mpr hm
  have hlo' : (a : ℝ) * M ≤ n := by exact_mod_cast (show a * M ≤ n from Nat.div_mul_le_self n M)
  have hhi' : (n : ℝ) ≤ 2 * ((a : ℝ) * M) := by exact_mod_cast hhi
  have hg : (padRows e F)ᴴ * padRows e F =
      ((a : ℝ) * M) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
    rw [padRows_gram, hf, smul_smul]
  refine ⟨Real.sqrt ((n : ℝ) / ((a : ℝ) * M)) • padRows e F, ?_, ?_⟩
  · rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, hg,
      smul_smul, Real.mul_self_sqrt (by positivity), smul_smul,
      div_mul_cancel₀ _ (mul_pos ha' hm').ne']
  · intro d b _ _ _ _ _ _ X hX hY
    have h := hr d b X hX hY
    simp only [← nuclear_eq_trace_abs, Fintype.card_fin] at h ⊢
    simp only [act_scale, nuclear_real_smul _ (Real.sqrt_nonneg _), ← Finset.mul_sum,
      padRows_trace]
    exact pad_bound hc (Nat.cast_nonneg _) ha' hm' hlo' hhi' h

end Pisier.Transfer
