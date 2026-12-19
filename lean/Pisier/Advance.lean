import Mathlib.Tactic.Abel
import Pisier.Split
import Pisier.Bessel
import Pisier.Detect

/-! A single layer either gives the trace estimate or propagates a bounded approximation. -/

noncomputable section
namespace Pisier
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

/-- A layer is fixed independently of all matrix coefficients and matrix sizes. -/
structure Layer (ι ω : Type) [Fintype ι] [Fintype ω] (b : ℕ) (ε : ℝ) where
  S : ω → Finset ι
  enumerate : ∀ t, Fin b ≃ ↥(S t)
  d : ℝ
  inc : Incidence S (b : ℝ) d ε
  z : ∀ t, ↥(S t) → ℂ
  phase_norm : ∀ t i, ‖z t i‖ = 1
  bound : Bessel (b : ℝ) S z

variable {ι ω m n : Type} [Fintype ι] [Fintype ω] [Fintype m] [Fintype n]
    {b : ℕ} {ε Γ L H H' σ a : ℝ}

/-- The fourth-moment constant before applying the square-root estimate. -/
def fourthBound (b : ℕ) (ε Γ L : ℝ) : ℝ :=
  2 * (Γ ^ 2 + (1 + ε) * L ^ 2 * Γ / (b : ℝ))

def Layer.forward (u : Layer ι ω b ε) (X : ι → Matrix m n ℂ) : ω → Matrix m n ℂ :=
  signedMix b u.S u.z X

omit [Fintype m] [Fintype n] in
theorem Layer.forward_sub (u : Layer ι ω b ε) (X Y : ι → Matrix m n ℂ) :
    u.forward (X - Y) = u.forward X - u.forward Y := by
  funext t
  simp only [Layer.forward, Pi.sub_apply, signedMix, rawSum, smul_sub, Finset.sum_sub_distrib]

variable [DecidableEq m] [DecidableEq n]

def Capped (X : ι → Matrix m n ℂ) (H : ℝ) : Prop :=
  ∀ i, X i * (X i)ᴴ ≤ H ^ 2 • (1 : Matrix m m ℂ)

omit [Fintype m] [DecidableEq n] in
theorem scale_one_mono {x y : ℝ} (h : x ≤ y) :
    x • (1 : Matrix m m ℂ) ≤ y • (1 : Matrix m m ℂ) := by
  rw [Matrix.le_iff, ← sub_smul]
  exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr h)

theorem Variance.mono {X : ι → Matrix m n ℂ} {Γ' : ℝ}
    (hv : Variance X Γ) (h : Γ ≤ Γ') : Variance X Γ' :=
  ⟨hv.left.trans (scale_one_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))),
    hv.right.trans (scale_one_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)))⟩

theorem Variance.shrink {X : ι → Matrix m n ℂ} (hv : Variance X Γ) (Y : ι → Matrix m n ℂ)
    (hl : ∀ i, Y i * (Y i)ᴴ ≤ X i * (X i)ᴴ)
    (hr : ∀ i, (Y i)ᴴ * Y i ≤ (X i)ᴴ * X i) : Variance Y Γ :=
  ⟨(Finset.sum_le_sum fun i _ => hl i).trans hv.left,
    (Finset.sum_le_sum fun i _ => hr i).trans hv.right⟩

variable [NeZero (8 * b ^ 3)]

/-- The trace inequality at one layer, written without any divisions by
cardinalities or by the fourth-moment constant. -/
def Layer.Detected (u : Layer ι ω b ε) (X : ι → Matrix m n ℂ) (Γ L σ : ℝ) : Prop :=
  (Fintype.card (ω × ZMod (8 * b ^ 3)) : ℝ) * (Fintype.card m : ℝ) * σ ^ 4 ≤
    Real.sqrt (Γ * fourthBound b ε Γ L) * ∑ p, nuclear (test u.S u.enumerate X p)

variable [Nonempty ι] [Nonempty ω] [Nonempty m] [DecidableEq ι]

omit [Nonempty ω] in
private theorem Layer.detect (u : Layer ι ω b ε) (X Y : ι → Matrix m n ℂ)
    (hΓ : 0 ≤ Γ) (hx : Variance X Γ) (hy : Variance Y Γ) (hc : Capped Y L)
    (hp : ∀ i, hs (Y i) ≤ (Y i * (X i)ᴴ).trace.re) (hσ : 0 ≤ σ) (he : σ ≤ rms Y) :
    u.Detected X Γ L σ := by
  have hm := pow_le_pow_left₀ hσ he 2
  rw [rms_sq, energy, le_div_iff₀ (mul_pos (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_pos.mpr Fintype.card_pos)), mul_comm (σ ^ 2)] at hm
  have h := detect_small u.S u.enumerate u.inc X Y hΓ (sq_nonneg σ) hx hy hc hp hm
  rw [← pow_mul] at h
  exact h

/-- No test has succeeded at this layer. A bounded approximation propagates to
the next layer with a controlled error. If H is already at most L, the input
energy must be small. -/
theorem Layer.advance (u : Layer ι ω b ε) (X W : ι → Matrix m n ℂ)
    (hΓ : 0 ≤ Γ) (hL : 0 < L) (hH : 0 ≤ H) (hσ : 0 ≤ σ)
    (hΔ : ε * Γ + (b : ℝ) * (Γ / L) ^ 2 ≤ σ ^ 2)
    (hv : Variance X Γ) (hw : Capped W H) (ha : rms (X - W) ≤ a)
    (hn : ¬ u.Detected X Γ L σ) :
    (H ≤ L → rms X ≤ a + σ) ∧
    (∀ H' : ℝ, 4 * H ^ 2 / (b : ℝ) ≤ H' ^ 2 →
      ∃ W' : ω → Matrix m n ℂ, Capped W' H' ∧ rms (u.forward X - W') ≤ 2 * a + 4 * σ) := by
  choose Y Z hyl hyr hzl hzr hy hp hz hzero hne using fun i => spectral_split (X i) hL hH
  have small : rms Y ≤ σ :=
    (lt_of_not_ge fun he => hn (u.detect X Y hΓ hv (hv.shrink Y hyl hyr) hy hp hσ he)).le
  have near : rms (X - (Y + Z)) ≤ a :=
    (rms_mono fun i => hne i (W i) (hw i)).trans ha
  have approx : rms (X - Z) ≤ a + σ := by
    have h : X - Z = X - (Y + Z) + Y := by abel
    rw [h]
    exact (rms_add _ _).trans (add_le_add near small)
  refine ⟨?_, ?_⟩
  · intro hl
    have h : Z = 0 := funext fun i => hzero i hl
    simpa only [h, sub_zero] using approx
  · intro T ht
    obtain ⟨V, hc, herr⟩ := sparse_step u.S u.inc u.z u.phase_norm Z hΓ hL hH
      (hv.shrink Z hzl hzr) hz
    refine ⟨V, fun t => (hc t).trans (scale_one_mono ht), ?_⟩
    have hvz : rms (u.forward Z - V) ≤ 2 * σ := by
      apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) hσ)
      rw [rms_sq, energy, div_le_iff₀ (mul_pos (Nat.cast_pos.mpr Fintype.card_pos)
        (Nat.cast_pos.mpr Fintype.card_pos))]
      refine herr.trans ?_
      refine (mul_le_mul_of_nonneg_left hΔ
        (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))).trans_eq ?_
      ring
    have hup : rms (u.forward (X - Z)) ≤ 2 * rms (X - Z) := u.bound.upper _
    rw [u.forward_sub] at hup
    calc
      _ = rms ((u.forward X - u.forward Z) + (u.forward Z - V)) := by rw [sub_add_sub_cancel]
      _ ≤ rms (u.forward X - u.forward Z) + rms (u.forward Z - V) := rms_add _ _
      _ ≤ _ := by linarith only [approx, hup, hvz]

end Pisier
