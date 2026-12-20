import Mathlib

/-! Uniform finite sampling and the two Fourier statistics of a sparse row. -/

noncomputable section
namespace Pisier.Scalar

def avg {α : Type} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card α : ℝ)

def score {α : Type} (b : ℕ) (Y : α → ℂ) (ω : Fin b → α) : ℝ :=
  ‖∑ i, Y (ω i)‖ ^ 2 / (b : ℝ)

abbrev Atom (N : ℕ) := ZMod N × Bool
abbrev Row (N b : ℕ) := Fin b → Atom N

def spin (s : Bool) : ℂ := if s then 1 else -1

def chi {N : ℕ} [NeZero N] (u x : ZMod N) : ℂ := ZMod.stdAddChar (x * u)

def wave {N : ℕ} [NeZero N] (signed : Bool) (u : ZMod N) (a : Atom N) : ℂ :=
  (if signed then spin a.2 else 1) * chi u a.1

def distinct {N b : ℕ} (x : Row N b) : Prop := Function.Injective (fun i => (x i).1)

def success {N b C : ℕ} [NeZero N] (x : Fin C → Row N b) (ε : ℝ) : Prop :=
  (∀ c, distinct (x c)) ∧
    (∀ u : ZMod N, 1 / 2 ≤ avg (fun c => score b (wave true u) (x c)) ∧
      avg (fun c => score b (wave true u) (x c)) ≤ 2) ∧
    (∀ u : ZMod N, u ≠ 0 → avg (fun c => score b (wave false u) (x c)) ≤ 1 + ε)

end Pisier.Scalar
