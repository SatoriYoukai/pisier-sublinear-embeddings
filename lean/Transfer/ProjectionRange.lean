import Transfer.Basic

/-! Coordinates on the range of an orthogonal projection, including rank zero. -/

namespace Pisier.Transfer
open scoped Matrix

variable {d : Type} [Fintype d] [DecidableEq d]

private theorem diagonal_range (z : d → ℂ)
    (hd : Matrix.diagonal z * Matrix.diagonal z = Matrix.diagonal z) :
    ∃ S : Finset d, ∃ E : Matrix d ↥S ℂ,
      Eᴴ * E = 1 ∧ E * Eᴴ = Matrix.diagonal z := by
  have hz (i : d) (hi : z i ≠ 0) : z i = 1 := by
    apply mul_left_cancel₀ hi
    rw [mul_one]
    have h := congrArg (fun M : Matrix d d ℂ => M i i) hd
    simpa only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] using h
  let S := Finset.univ.filter fun i => z i ≠ 0
  let E : Matrix d ↥S ℂ := Matrix.of fun i j => if i = j.val then 1 else 0
  refine ⟨S, E, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Finset.sum_eq_single i.val]
    · by_cases h : i = j
      · subst j
        simp [E]
      · have hne : i.val ≠ j.val := fun he => h (Subtype.ext he)
        simp [E, hne, h]
    · intro k _ hk
      simp [E, hk]
    · simp
  · apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    by_cases hi : i ∈ S
    · have hz' := hz i (Finset.mem_filter.mp hi).2
      rw [Finset.sum_eq_single (⟨i, hi⟩ : ↥S)]
      · by_cases h : i = j
        · subst j
          simp [E, hz']
        · simp [E, h, Ne.symm h]
      · intro k _ hk
        have hne : i ≠ k.val := fun he => hk (Subtype.ext he.symm)
        simp [E, hne]
      · simp
    · have hzero : z i = 0 := by simpa [S] using hi
      rw [Matrix.diagonal_apply, hzero, ite_self]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : i ≠ k.val := fun he => hi (he.symm ▸ k.property)
      simp [E, hne]

/-- The columns of J form an orthonormal basis of the range of P. -/
theorem projection_range {P : Matrix d d ℂ} (hp : Pᴴ = P) (hi : P * P = P) :
    ∃ S : Finset d, ∃ J : Matrix d ↥S ℂ, Jᴴ * J = 1 ∧ J * Jᴴ = P := by
  have hP : P.IsHermitian := hp
  let U := hP.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ (Matrix d d ℂ) U
  let z : d → ℂ := fun i => (hP.eigenvalues i : ℂ)
  have hdiag : P = φ (Matrix.diagonal z) := by
    simpa only [φ, z, U, Unitary.conjStarAlgAut_apply, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hP.spectral_theorem
  have hd : Matrix.diagonal z * Matrix.diagonal z = Matrix.diagonal z := by
    apply φ.injective
    rw [map_mul]
    change φ (Matrix.diagonal z) * φ (Matrix.diagonal z) = φ (Matrix.diagonal z)
    rw [← hdiag, hi]
  obtain ⟨S, E, he, he'⟩ := diagonal_range z hd
  let V : Matrix d d ℂ := U
  have hv : Vᴴ * V = 1 := Unitary.coe_star_mul_self U
  refine ⟨S, V * E, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V E,
      hv, Matrix.one_mul, he]
  · rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc (V * E) Eᴴ Vᴴ,
      Matrix.mul_assoc V E Eᴴ, he']
    exact hdiag.symm

end Pisier.Transfer
