import Frame.Basic

/-! A single scalar matrix represents the stacked tests at every rectangular size. -/

namespace Pisier

variable {ι κ δ α m n : Type}

/-- Composition of scalar actions on matrix-valued tuples. -/
theorem act_mul [Fintype ι] [Fintype δ] (A : Matrix κ ι ℂ) (B : Matrix ι δ ℂ)
    (X : δ → Matrix m n ℂ) :
    act (A * B) X = act A (act B X) := by
  funext j
  simp only [act, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

-- Both the transition and the test combine a selected list of existing rows.
private theorem combine_rows [Fintype ι] [Fintype α] (c : ℝ) (z : α → ℂ)
    (σ : α → κ) (T : Matrix κ ι ℂ) (X : ι → Matrix m n ℂ) :
    (∑ i, (c • ∑ j, z j * T (σ j) i) • X i) =
      c • ∑ j, z j • act T X (σ j) := by
  simp only [smul_assoc]
  rw [← Finset.smul_sum]
  apply congrArg (fun Y : Matrix m n ℂ => c • Y)
  simp only [act, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

variable {I : ℕ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
    {r b : ℕ} {ε : ℝ}

private theorem evolve_rep (A : Layers I r b ε) (t : ℕ) (ht : t ≤ r) :
    ∃ T : Matrix (I t) (I 0) ℂ, ∀ (m n : Type) (X : I 0 → Matrix m n ℂ),
      act T X = evolve A X t := by
  induction t with
  | zero =>
    refine ⟨1, ?_⟩
    intro m n X
    rw [evolve_zero]
    funext i
    simp [act, Matrix.one_apply]
  | succ t ih =>
    have htr : t < r := ht
    obtain ⟨T, hT⟩ := ih htr.le
    let u := A t htr.le
    let U : Matrix (I (t + 1)) (I 0) ℂ := Matrix.of fun j i =>
      (Real.sqrt (b : ℝ))⁻¹ • ∑ a : u.S j, u.z j a * T a i
    refine ⟨U, ?_⟩
    intro m n X
    rw [evolve_succ A X t htr, ← hT m n X]
    funext j
    exact combine_rows (Real.sqrt (b : ℝ))⁻¹ (u.z j) (fun a => a.val) T X

/-- The order of the quantifiers makes the coefficients independent of the
matrix dimensions and of the tuple. Replicas use the very same scalar row. -/
theorem representation [NeZero (8 * b ^ 3)] (A : Layers I r b ε) (C : ℕ) :
    ∃ R : Matrix (Samples I r b C) (I 0) ℂ,
      ∀ (m n : Type) (X : I 0 → Matrix m n ℂ), act R X = stacked A C X := by
  choose T hT using fun t : Fin (r + 1) => evolve_rep A t.val (Nat.le_of_lt_succ t.isLt)
  let u (t : Fin (r + 1)) := A t.val (Nat.le_of_lt_succ t.isLt)
  let R : Matrix (Samples I r b C) (I 0) ℂ := Matrix.of fun p i =>
    (Real.sqrt (b : ℝ))⁻¹ • ∑ j : Fin b,
      phase p.2.1.2 j * T p.1 ((u p.1).enumerate p.2.1.1 j) i
  refine ⟨R, ?_⟩
  intro m n X
  funext p
  change act R X p = test (u p.1).S (u p.1).enumerate (evolve A X p.1.val) p.2.1
  rw [← hT p.1 m n X]
  exact combine_rows (Real.sqrt (b : ℝ))⁻¹ (phase p.2.1.2)
    (fun j : Fin b => ((u p.1).enumerate p.2.1.1 j).val) (T p.1) X

end Pisier
