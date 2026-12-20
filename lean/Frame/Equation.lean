import Frame.Array

/-! The square-root hypotheses and the usual right absolute value in equation (R). -/

namespace Pisier
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]

/- Adjoining 1 makes the set nonempty even if the matrix has rank zero. -/
omit [DecidableEq m] in
private theorem frame_gap (e : m → ℝ) (he : ∀ i, 0 ≤ e i) :
    ∃ L H : ℝ, 0 < L ∧ 0 ≤ H ∧ ∀ i, e i = 0 ∨ L ^ 2 ≤ e i ∧ e i ≤ H ^ 2 := by
  let S := insert (1 : ℝ) ((Finset.univ.image e).filter (fun x => 0 < x))
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  have hpos (x : ℝ) (hx : x ∈ S) : 0 < x := by
    rcases Finset.mem_insert.mp hx with h | h
    · exact h.symm ▸ zero_lt_one
    · exact (Finset.mem_filter.mp h).2
  have hl := hpos _ (S.min'_mem hS)
  have hh := hpos _ (S.max'_mem hS)
  refine ⟨Real.sqrt (S.min' hS), Real.sqrt (S.max' hS),
    Real.sqrt_pos.mpr hl, Real.sqrt_nonneg _, ?_⟩
  intro i
  rcases (he i).eq_or_lt with hi | hi
  · exact Or.inl hi.symm
  right
  have hiS : e i ∈ S := Finset.mem_insert_of_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hi⟩)
  rw [Real.sq_sqrt hl.le, Real.sq_sqrt hh.le]
  exact ⟨S.min'_le _ hiS, S.le_max' _ hiS⟩

theorem nuclear_eq_trace_abs [DecidableEq n] (X : Matrix m n ℂ) :
    nuclear X = (CFC.sqrt (Xᴴ * X)).trace.re := by
  classical
  obtain ⟨L, H, hL, hH, hg⟩ := frame_gap _ (eigenvalues_self_mul_conjTranspose_nonneg X)
  obtain ⟨A, B, hx, hab, _, _⟩ := balanced_factors X hL hH hg
  have hleft : X * Xᴴ = (A * Aᴴ) * (A * Aᴴ) := by
    rw [hx, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc A Bᴴ (B * Aᴴ),
      ← Matrix.mul_assoc Bᴴ B Aᴴ, ← hab]
    simp only [Matrix.mul_assoc]
  have hright : Xᴴ * X = (B * Bᴴ) * (B * Bᴴ) := by
    rw [hx, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc B Aᴴ (A * Bᴴ),
      ← Matrix.mul_assoc Aᴴ A Bᴴ, hab]
    simp only [Matrix.mul_assoc]
  rw [nuclear_eq_trace_sqrt, hleft, hright,
    CFC.sqrt_mul_self _ (posSemidef_self_mul_conjTranspose A).nonneg,
    CFC.sqrt_mul_self _ (posSemidef_self_mul_conjTranspose B).nonneg,
    trace_mul_comm A, trace_mul_comm B, hab]

private theorem gram_of_sqrt_le_one (A : Matrix m m ℂ) (ha : 0 ≤ A)
    (h : CFC.sqrt A ≤ 1) : A ≤ 1 := by
  let B := CFC.sqrt A
  let T := CFC.sqrt B
  have hb : 0 ≤ B := CFC.sqrt_nonneg _
  have ht : 0 ≤ T := CFC.sqrt_nonneg _
  have he : T * T = B := CFC.sqrt_mul_sqrt_self _ hb
  have hf : B * B = A := CFC.sqrt_mul_sqrt_self _ ha
  change B ≤ 1 at h
  have hx := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same T
  rw [(Matrix.nonneg_iff_posSemidef.mp ht).1.eq, Matrix.mul_sub,
    Matrix.mul_one, Matrix.sub_mul, he] at hx
  have he' : T * B * T = A := by
    calc
      _ = T * (T * T) * T := by rw [he]
      _ = (T * T) * (T * T) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [he, hf]
  rw [he'] at hx
  exact (Matrix.le_iff.mpr hx).trans h

/-- Written with the square roots of both covariances and Tr |X|. -/
def EquationR {ω ι : Type} [Fintype ω] [Fintype ι]
    (F : Matrix ω ι ℂ) (c : ℝ) : Prop :=
  ∀ (d e : Type) [Fintype d] [Fintype e] [DecidableEq d] [DecidableEq e]
    [Nonempty d] [Nonempty e] (X : ι → Matrix d e ℂ),
    CFC.sqrt (∑ i, X i * (X i)ᴴ) = 1 → CFC.sqrt (∑ i, (X i)ᴴ * X i) ≤ 1 →
      c * (Fintype.card d : ℝ) ≤
        (∑ s, (CFC.sqrt ((act F X s)ᴴ * act F X s)).trace.re) / (Fintype.card ω : ℝ)

theorem FlatFrame.equationR {ω ι : Type} [Fintype ω] [Fintype ι] [DecidableEq ι]
    {F : Matrix ω ι ℂ} {c : ℝ} (h : FlatFrame F c) : EquationR F c := by
  intro d e _ _ _ _ _ _ X ha hb
  have hA : 0 ≤ ∑ i, X i * (X i)ᴴ :=
    Finset.sum_nonneg fun i _ => (posSemidef_self_mul_conjTranspose (X i)).nonneg
  have hB : 0 ≤ ∑ i, (X i)ᴴ * X i :=
    Finset.sum_nonneg fun i _ => (posSemidef_conjTranspose_mul_self (X i)).nonneg
  have hEq := (CFC.sqrt_mul_sqrt_self _ hA).symm
  rw [ha, Matrix.one_mul] at hEq
  simpa only [nuclear_eq_trace_abs] using
    h.2 d e X hEq (gram_of_sqrt_le_one _ hB hb)

/-- The deterministic implication from scalar systems to normalized arrays
satisfying (R) on all rectangular matrices, with the stated sample bound. -/
theorem equationR_of_scalar {k r : ℕ} {D : ℝ} (hk : 0 < k) (hr : 0 < r)
    (h : ScalarInput k r D) :
    0 < frameConstant r ∧
      ∃ M : ℕ, 0 < M ∧ (M : ℝ) ≤
        64 * ((r : ℝ) + 1) * (k : ℝ) ^ (1 + 3 / (r : ℝ)) *
          (D * Real.log (2 * (k : ℝ))) ^ (r + 1) ∧
        ∃ F : Matrix (Fin M) (Fin k) ℂ, Fᴴ * F = (M : ℝ) • (1 : Matrix (Fin k) (Fin k) ℂ) ∧
          EquationR F (frameConstant r) := by
  obtain ⟨hc, M, hM, bound, F, hf⟩ := array_of_scalar hk hr h
  exact ⟨hc, M, hM, bound, F, by simpa only [Fintype.card_fin] using hf.1, hf.equationR⟩

end Pisier
