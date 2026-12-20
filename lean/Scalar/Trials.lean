import Scalar.Basic

/-! A common list for the two signs of the deviation and both Fourier tests. -/

noncomputable section
namespace Pisier.Scalar

variable {N b C : ℕ} [NeZero N]

/-- For the unsigned zero frequency no estimate is needed. Use the signed
zero frequency there too, so that every tested summand is centered. -/
def probe (s : Bool) (u : ZMod N) := wave (if u = 0 then true else s) u

theorem probe_unit (s : Bool) (u : ZMod N) (x : Atom N) : ‖probe s u x‖ = 1 := by
  have h : ‖chi u x.1‖ = 1 := AddChar.norm_apply _ _
  unfold probe wave
  rw [norm_mul, h, mul_one]
  have hspin : ‖spin x.2‖ = 1 := by unfold spin; split <;> simp
  cases (if u = 0 then true else s) <;> simp [hspin]

theorem probe_centered (s : Bool) (u : ZMod N) : (∑ x : Atom N, probe s u x) = 0 := by
  unfold probe
  by_cases h : (if u = 0 then true else s) = true
  · rw [h, Fintype.sum_prod_type]
    simp [wave, spin]
  · have hs : (if u = 0 then true else s) = false := Bool.eq_false_iff.mpr h
    have hu : u ≠ 0 := fun hu => h (by simp [hu])
    rw [hs, Fintype.sum_prod_type_right]
    have he : (∑ x : ZMod N, chi u x) = 0 := by
      unfold chi
      rw [AddChar.sum_mulShift u (ZMod.isPrimitive_stdAddChar N), if_neg hu, Nat.cast_zero]
    simp [wave, he]

abbrev TestIndex (N : ℕ) := Bool × Bool × ZMod N

def side (v : Bool) : ℝ := if v then 1 else -1

def deviation (t δ : ℝ) (j : TestIndex N) (x : Row N b) : ℝ :=
  t * (side j.1 * (score b (probe j.2.1 j.2.2) x - 1) - δ)

private theorem deviation_sum (x : Fin C → Row N b) {t δ : ℝ} (ht : 0 < t) (hc : 0 < C)
    (h : ∀ j, (∑ c, deviation t δ j (x c)) < 0) (s : Bool) (u : ZMod N) :
    1 - δ ≤ avg (fun c => score b (probe s u) (x c)) ∧
      avg (fun c => score b (probe s u) (x c)) ≤ 1 + δ := by
  have aux (v : Bool) := h (v, s, u)
  have hc' : 0 < (C : ℝ) := Nat.cast_pos.mpr hc
  have ht' (v : Bool) := aux v
  simp only [deviation, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at ht'
  have drop {z : ℝ} (hz : t * z < 0) : z < 0 :=
    lt_of_not_ge (fun hz' => (not_lt_of_ge (mul_nonneg ht.le hz')) hz)
  have plus := drop (ht' true)
  have minus := drop (ht' false)
  simp [side] at plus minus
  rw [avg, Fintype.card_fin, le_div_iff₀ hc', div_le_iff₀ hc']
  constructor <;> linarith only [plus, minus]

theorem successful (x : Fin C → Row N b) {t δ ε : ℝ} (ht : 0 < t) (hc : 0 < C)
    (hδ : δ ≤ 1 / 2) (hε : δ ≤ ε) (hd : ∀ c, distinct (x c))
    (h : ∀ j, (∑ c, deviation t δ j (x c)) < 0) : success x ε := by
  refine ⟨hd, ?_, ?_⟩
  · intro u
    have e := deviation_sum x ht hc h true u
    simp only [probe, ite_self] at e
    exact ⟨le_trans (by linarith only [hδ]) e.1, e.2.trans (by linarith only [hδ])⟩
  · intro u hu
    have e := (deviation_sum x ht hc h false u).2
    simp only [probe, if_neg hu] at e
    exact e.trans (by linarith only [hε])

end Pisier.Scalar
