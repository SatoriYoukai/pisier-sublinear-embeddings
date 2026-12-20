import Pisier.Average

/-! Scalar matrix actions and uniform finite row replication. -/

noncomputable section
namespace Pisier
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {ι κ m n : Type}

/-- Scalar action on the tuple index, extended to every rectangular matrix size. -/
def act [Fintype ι] (T : Matrix κ ι ℂ) (X : ι → Matrix m n ℂ) (j : κ) : Matrix m n ℂ :=
  ∑ i, T j i • X i

/-- The disjoint union of the tests with the prescribed row multiplicities. -/
abbrev Samples (I : ℕ → Type) (r b C : ℕ) :=
  Σ t : Fin (r + 1), (I (t.val + 1) × ZMod (8 * b ^ 3)) × Fin (C ^ (r - t.val))

def sampleCount (k r b C : ℕ) : ℕ := 8 * b ^ 3 * (r + 1) * (k * C ^ (r + 1))

variable {I : ℕ → Type} [∀ t, Fintype (I t)] {r b : ℕ} {ε : ℝ}

abbrev Layers (I : ℕ → Type) [∀ t, Fintype (I t)] (r b : ℕ) (ε : ℝ) :=
  ∀ t, t ≤ r → Layer (I t) (I (t + 1)) b ε

/-- Every index after r is set to zero and is unused by the tests. -/
def evolve (A : Layers I r b ε) (X : I 0 → Matrix m n ℂ) :
    ∀ t, I t → Matrix m n ℂ
  | 0 => X
  | t + 1 => if h : t < r then (A t h.le).forward (evolve A X t) else 0

theorem evolve_zero (A : Layers I r b ε) (X : I 0 → Matrix m n ℂ) :
    evolve A X 0 = X := rfl

theorem evolve_succ (A : Layers I r b ε) (X : I 0 → Matrix m n ℂ)
    (t : ℕ) (ht : t < r) : evolve A X (t + 1) = (A t ht.le).forward (evolve A X t) := by
  rw [evolve, dif_pos ht]

def stacked [NeZero (8 * b ^ 3)] (A : Layers I r b ε) (C : ℕ)
    (X : I 0 → Matrix m n ℂ) (p : Samples I r b C) : Matrix m n ℂ :=
  let u := A p.1.val (Nat.le_of_lt_succ p.1.isLt)
  test u.S u.enumerate (evolve A X p.1.val) p.2.1

end Pisier
