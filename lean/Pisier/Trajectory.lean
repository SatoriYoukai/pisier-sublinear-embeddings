import Pisier.Advance
import Pisier.Parameters
import Mathlib.Tactic.FieldSimp

/-!
Iteration along a prescribed finite chain of scalar operators. The family I
may vary with the layer. Only maps numbered 0 through r are needed, and only
maps numbered 0 through r-1 are used to evolve matrix coefficients.
-/

noncomputable section
namespace Pisier
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The first variance inequality controls each individual row Gram. -/
theorem initial_cap {ι : Type} [Fintype ι] (X : ι → Matrix m n ℂ)
    (hv : Variance X 1) (b : ℕ) : Capped X (parH (Fintype.card ι) b 0) := by
  intro i
  rw [parH_zero, Real.sq_sqrt (Nat.cast_nonneg _)]
  have h := hv.left
  rw [mul_one] at h
  exact (Finset.single_le_sum (f := fun j => X j * (X j)ᴴ)
    (fun j _ => (posSemidef_self_mul_conjTranspose (X j)).nonneg)
    (Finset.mem_univ i)).trans h

variable {I : ℕ → Type} [∀ t, Fintype (I t)] [∀ t, Nonempty (I t)]
    {b r : ℕ} {ε : ℝ}

/-- Bessel bounds propagate the two variances and prevent the energy from
decreasing faster than one half per stage. -/
theorem trajectory_bounds
    (A : ∀ t, t ≤ r → Layer (I t) (I (t + 1)) b ε)
    (X : ∀ t, I t → Matrix m n ℂ) (hv : Variance (X 0) 1)
    (hf : ∀ t (ht : t < r), X (t + 1) = (A t ht.le).forward (X t)) :
    ∀ t, t ≤ r → Variance (X t) ((2 : ℝ) ^ t) ∧
      energy (X 0) ≤ (2 : ℝ) ^ t * energy (X t) := by
  intro t
  induction t with
  | zero => exact fun _ => by simpa only [pow_zero, one_mul, le_refl, and_true] using hv
  | succ t ih =>
    intro ht
    have lt : t < r := ht
    obtain ⟨h, e⟩ := ih lt.le
    rw [hf t lt, pow_succ', Layer.forward]
    refine ⟨(A t lt.le).bound.variance (X t) h, e.trans ?_⟩
    have hl := (A t lt.le).bound.lower (X t)
    rw [mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hl]) (by positivity)

variable [∀ t, DecidableEq (I t)] [Nonempty m] [NeZero (8 * b ^ 3)]

/-- The tests and transitions are specified before X. Starting with variance
at most one and the stated energy, at least one of the r+1 local trace tests
detects the tuple. No spectral-window or approximation hypotheses are needed
on X itself. -/
theorem trajectory (hr : 0 < r) (hb : 0 < b) (hkb : Fintype.card (I 0) ≤ b ^ r)
    (A : ∀ t, t ≤ r → Layer (I t) (I (t + 1)) b (parEps r))
    (X : ∀ t, I t → Matrix m n ℂ)
    (hv : Variance (X 0) 1)
    (he : 1 / (((r : ℝ) + 1) * parGamma r) ≤ energy (X 0))
    (hf : ∀ t (ht : t < r), X (t + 1) = (A t ht.le).forward (X t)) :
    ∃ t, ∃ ht : t ≤ r, (A t ht).Detected (X t) (parGamma r) (parL r b) (parSigma r) := by
  let k := Fintype.card (I 0)
  obtain ⟨hg, _, hs, hL, hΔ, hH, hnext, hlast, herr⟩ :=
    parameters r k b hr Fintype.card_pos hb hkb
  have bounds := trajectory_bounds A X hv hf
  have variance (t : ℕ) (ht : t ≤ r) : Variance (X t) (parGamma r) :=
    (bounds t ht).1.mono (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ht)
  by_contra hn
  have miss (t : ℕ) (ht : t ≤ r) : ¬ (A t ht).Detected (X t) (parGamma r)
      (parL r b) (parSigma r) := fun h => hn ⟨t, ht, h⟩
  have close : ∀ t, t ≤ r → ∃ W : I t → Matrix m n ℂ, Capped W (parH k b t) ∧
      rms (X t - W) ≤ 4 * ((2 : ℝ) ^ t - 1) * parSigma r := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨X 0, initial_cap (X 0) hv b, ?_⟩
      rw [sub_self, rms_zero, pow_zero, sub_self, mul_zero, zero_mul]
    | succ t ih =>
      intro ht
      have lt : t < r := ht
      obtain ⟨W, hw, ha⟩ := ih lt.le
      obtain ⟨V, hV, hv'⟩ := ((A t lt.le).advance (X t) W
        (zero_le_one.trans hg) hL (hH t) hs.le hΔ (variance t lt.le)
        hw ha (miss t lt.le)).2 _ (hnext t)
      refine ⟨V, hV, ?_⟩
      rw [hf t lt]
      exact hv'.trans_eq (by rw [pow_succ]; ring)
  obtain ⟨W, hw, ha⟩ := close r le_rfl
  have hu := ((A r le_rfl).advance (X r) W (zero_le_one.trans hg) hL (hH r) hs.le hΔ
    (variance r le_rfl) hw ha (miss r le_rfl)).1 hlast
  have hlow : parE r ≤ energy (X r) := by
    apply le_of_mul_le_mul_left _ (parGamma_pos r)
    refine le_trans (le_of_eq ?_) (he.trans (bounds r le_rfl).2)
    rw [parE, sq, ← mul_assoc, mul_comm ((r : ℝ) + 1) (parGamma r)]
    field_simp [(parGamma_pos r).ne']
  exact (not_lt_of_ge (Real.sqrt_le_sqrt hlow)) (hu.trans_lt herr)

end Pisier
