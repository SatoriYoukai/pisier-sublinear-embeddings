import Frame.Gram
import Frame.Statement
import Frame.Represent
import Frame.Normalize
import Frame.Input
import Frame.StackEnergy
import Frame.Trace

/-! Assemble a single Parseval frame from the tests, with a uniform lower trace bound. -/

noncomputable section
namespace Pisier
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {ι ω m n : Type} [Fintype ι] [Fintype ω]

omit [Fintype ω] in
theorem act_scale (c : ℝ) (R : Matrix ω ι ℂ) (X : ι → Matrix m n ℂ) (p : ω) :
    act (c • R) X p = c • act R X p := by
  simp only [act, Matrix.smul_apply, smul_assoc, Finset.smul_sum]

variable [DecidableEq ι]

/-- For a raw matrix R with N rows, take T = √(N/(r+1)) (RᴴR)⁻¹ᐟ².
The entire stack is rescaled by √(r+1) after multiplying on the right by T. -/
def initialTransform (R : Matrix ω ι ℂ) (r : ℕ) : Matrix ι ι ℂ :=
  frameNormalizer R ((Fintype.card ω : ℝ) / ((r : ℝ) + 1))

def assembledFrame (R : Matrix ω ι ℂ) (r : ℕ) : Matrix ω ι ℂ :=
  Real.sqrt ((r : ℝ) + 1) • (R * initialTransform R r)

theorem normalize_stack [Nonempty ι] (R : Matrix ω ι ℂ) (r : ℕ)
    (hω : 0 < (Fintype.card ω : ℝ))
    (he : ∀ X : ι → Matrix Unit Unit ℂ,
      energy X / ((r : ℝ) + 1) ≤ energy (act R X) ∧
      energy (act R X) ≤ parGamma r * energy X) :
    (assembledFrame R r)ᴴ * assembledFrame R r =
        (Fintype.card ω : ℝ) • (1 : Matrix ι ι ℂ) ∧
      ((Fintype.card ι : ℝ) * (1 / (((r : ℝ) + 1) * parGamma r))) •
        (1 : Matrix ι ι ℂ) ≤ (initialTransform R r)ᴴ * initialTransform R r ∧
      (initialTransform R r)ᴴ * initialTransform R r ≤
        (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℂ) := by
  obtain ⟨hl, hu⟩ := frame_gram R hω r he
  have hk : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ht : 0 < (r : ℝ) + 1 := by positivity
  have hg := parGamma_pos r
  obtain ⟨hF, hT, hT'⟩ := frameNormalizer_spec R _ _
    ((Fintype.card ω : ℝ) / ((r : ℝ) + 1))
    (by positivity) (by positivity) (div_pos hω ht) hl hu
  constructor
  · unfold assembledFrame initialTransform
    rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, hF, smul_smul,
      Real.mul_self_sqrt ht.le, smul_smul, mul_div_cancel₀ _ ht.ne']
  · have low : ((Fintype.card ω : ℝ) / ((r : ℝ) + 1)) /
        ((Fintype.card ω : ℝ) * parGamma r / (Fintype.card ι : ℝ)) =
        (Fintype.card ι : ℝ) * (1 / (((r : ℝ) + 1) * parGamma r)) := by field_simp
    have high : ((Fintype.card ω : ℝ) / ((r : ℝ) + 1)) /
        ((Fintype.card ω : ℝ) / ((Fintype.card ι : ℝ) * ((r : ℝ) + 1))) =
        (Fintype.card ι : ℝ) := by field_simp
    rw [low] at hT
    rw [high] at hT'
    exact ⟨hT, hT'⟩

variable {I : ℕ → Type} [∀ t, Fintype (I t)] [∀ t, Nonempty (I t)]
    [∀ t, DecidableEq (I t)] {r b C : ℕ} [NeZero (8 * b ^ 3)]

/-- A single matrix F works for every matrix size and every flat rectangular
tuple. The hypotheses now refer only to the scalar system and its sizes. -/
theorem assemble (A : Layers I r b (parEps r)) (hr : 0 < r) (hb : 0 < b)
    (hkb : Fintype.card (I 0) ≤ b ^ r) (hC : 0 < C)
    (hI : ∀ t, t ≤ r + 1 → Fintype.card (I t) = Fintype.card (I 0) * C ^ t) :
    ∃ F : Matrix (Samples I r b C) (I 0) ℂ, FlatFrame F (frameConstant r) := by
  obtain ⟨R, hR⟩ := representation A C
  have hω : 0 < (Fintype.card (Samples I r b C) : ℝ) := by
    rw [samples_card b hC hI, sampleCount]
    have hk : 0 < Fintype.card (I 0) := Fintype.card_pos
    positivity
  obtain ⟨hn, hlow, hhigh⟩ := normalize_stack R r hω (fun X => by
    rw [hR]
    exact stacked_energy A hC hI X)
  refine ⟨assembledFrame R r, hn, ?_⟩
  intro m n _ _ _ _ _ _ Y hy hz
  have hg := parGamma_pos r
  obtain ⟨hv, he⟩ := initial_bounds (initialTransform R r) Y
    (1 / (((r : ℝ) + 1) * parGamma r)) (by positivity) hlow hhigh hy hz
  have hact (p : Samples I r b C) : act (assembledFrame R r) Y p =
      Real.sqrt ((r : ℝ) + 1) • stacked A C (act (initialTransform R r) Y) p := by
    rw [assembledFrame, act_scale, act_mul, hR]
  rw [frameConstant_eq r b hb]
  simp only [hact]
  exact stacked_trace A hr hb hkb hC hI _ hv he

end Pisier
