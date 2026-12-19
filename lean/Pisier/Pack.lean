import Pisier.Basic
import Mathlib.Data.Matrix.Block

/-! Horizontal concatenation and the off-diagonal energy of its Gram matrix. -/

noncomputable section
namespace Pisier
open scoped Matrix ComplexOrder MatrixOrder

variable {ι m n k : Type}

/-- Concatenate the matrices along their column indices. -/
def pack (A : ι → Matrix m k ℂ) : Matrix m (ι × k) ℂ :=
  Matrix.of fun r p => A p.1 r p.2

variable [Fintype ι] [Fintype k]

theorem pack_mul (A : ι → Matrix m k ℂ) (B : ι → Matrix n k ℂ) :
    pack A * (pack B)ᴴ = ∑ i, A i * (B i)ᴴ := by
  apply Matrix.ext
  intro r s
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply,
    Matrix.conjTranspose_apply, pack, Matrix.of_apply]

private theorem hs_overlap [Fintype m] (X Y : Matrix m k ℂ) :
    hs (Xᴴ * Y) = ((X * Xᴴ * (Y * Yᴴ)).trace).re := by
  rw [hs, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.trace_mul_cycle' (Xᴴ * Y) Yᴴ X]
  simp only [Matrix.mul_assoc]

variable [DecidableEq ι]

-- Factor each block, then concatenate the factors on the diagonal.
private theorem block_psd (T : ι → Matrix k k ℂ) (hT : ∀ i, 0 ≤ T i) :
    (Matrix.blockDiagonal T).PosSemidef := by
  classical
  have hex : ∀ i, ∃ B : Matrix k k ℂ, T i = Bᴴ * B :=
    fun i => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hT i)
  obtain ⟨B, hB⟩ := Classical.axiomOfChoice hex
  rw [funext hB, Matrix.blockDiagonal_mul (fun i => (B i)ᴴ) B,
    ← Matrix.blockDiagonal_conjTranspose B]
  exact Matrix.posSemidef_conjTranspose_mul_self _

-- Mathlib places the block index last. Swap both indices to match 'pack'.
private def blocks (T : ι → Matrix k k ℂ) : Matrix (ι × k) (ι × k) ℂ :=
  (Matrix.blockDiagonal T).submatrix (Equiv.prodComm ι k) (Equiv.prodComm ι k)

private theorem blocks_le [DecidableEq k] (T : ι → Matrix k k ℂ) (L : ℝ)
    (h : ∀ i, T i ≤ L • (1 : Matrix k k ℂ)) :
    blocks T ≤ L • (1 : Matrix (ι × k) (ι × k) ℂ) := by
  have hp := block_psd (L • (1 : ι → Matrix k k ℂ) - T)
    (fun i => sub_nonneg.mpr (h i))
  rw [Matrix.blockDiagonal_sub, Matrix.blockDiagonal_smul, Matrix.blockDiagonal_one] at hp
  have hs' := hp.submatrix (Equiv.prodComm ι k)
  change (L • ((1 : Matrix (k × ι) (k × ι) ℂ).submatrix
    (Equiv.prodComm ι k) (Equiv.prodComm ι k)) - blocks T).PosSemidef at hs'
  rw [Matrix.submatrix_one_equiv] at hs'
  exact Matrix.le_iff.mpr hs'

variable [Fintype m]

omit [Fintype ι] [Fintype k] in
private theorem off_block (A : ι → Matrix m k ℂ) (i j : ι) (a b : k) :
    ((pack A)ᴴ * pack A - blocks (fun t => (A t)ᴴ * A t)) (i, a) (j, b) =
      if i = j then 0 else ((A i)ᴴ * A j) a b := by
  change ((A i)ᴴ * A j) a b - (if i = j then ((A i)ᴴ * A i) a b else 0) = _
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij]

/-- Discard the diagonal Gram blocks. The remaining squared norm counts
each ordered pair of distinct blocks exactly once. -/
theorem pack_defect [DecidableEq k] (A : ι → Matrix m k ℂ) (L : ℝ)
    (h : ∀ i, (A i)ᴴ * A i ≤ L • (1 : Matrix k k ℂ)) :
    ∃ D : Matrix (ι × k) (ι × k) ℂ, D ≤ L • (1 : Matrix (ι × k) (ι × k) ℂ) ∧
      hs ((pack A)ᴴ * pack A - D) = cross (fun i => A i * (A i)ᴴ) := by
  refine ⟨blocks (fun i => (A i)ᴴ * A i), blocks_le _ L h, ?_⟩
  rw [hs_eq_sum, cross]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · simp only [off_block, if_pos hij]
    simp
  · rw [if_neg hij, ← hs_overlap, hs_eq_sum]
    simp only [off_block, if_neg hij]

end Pisier
