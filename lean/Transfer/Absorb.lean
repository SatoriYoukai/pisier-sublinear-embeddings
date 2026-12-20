import Transfer.Basic

/-! Absorbing the two coupled trace estimates with one constant for 1 ≤ q < 2. -/

noncomputable section
namespace Pisier.Transfer

def loss (c : ℝ) : ℝ := 4 * (16 * (16 / c ^ 2) ^ 2 / c ^ 2) / (c / 4) ^ 2

private theorem scale_lower {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    16 ≤ 16 / c ^ 2 :=
  le_div_self (by norm_num) (by positivity) (pow_le_one₀ hc.le hc1)

theorem loss_ge_one {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) : 1 ≤ loss c := by
  have hl : 1 ≤ 16 / c ^ 2 := by linarith only [scale_lower hc hc1]
  have hl2 : 1 ≤ (16 / c ^ 2) ^ 2 := one_le_pow₀ hl
  have hd : 1 ≤ 16 * (16 / c ^ 2) ^ 2 / c ^ 2 := by
    apply (one_le_div (by positivity : 0 < c ^ 2)).mpr
    exact (pow_le_one₀ hc.le hc1).trans (by linarith only [hl2])
  unfold loss
  apply (one_le_div (by positivity : 0 < (c / 4) ^ 2)).mpr
  have hb : c / 4 ≤ 1 := by linarith only [hc1]
  exact (pow_le_one₀ (by positivity : 0 ≤ c / 4) hb).trans (by linarith only [hd])

private theorem add_coupled {A B M x y z W : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hm : 0 ≤ M)
    (hx : x ≤ 1 / 4) (hy : y ≤ 1 / 4) (hz : z ≤ W / 4)
    (h : (1 - x) * A ≤ y * B + z * M)
    (h' : (1 - x) * B ≤ y * A + z * M) : A + B ≤ W * M := by
  linarith only [h, h', mul_le_mul_of_nonneg_right hx ha, mul_le_mul_of_nonneg_right hx hb,
    mul_le_mul_of_nonneg_right hy ha, mul_le_mul_of_nonneg_right hy hb,
    mul_le_mul_of_nonneg_right hz hm]

private theorem root_bound {q X M W : ℝ} (hq : 1 ≤ q) (hx : 0 ≤ X)
    (hm : 0 ≤ M) (hw : 1 ≤ W) (h : X ≤ W * M) : X ^ (1 / q) ≤ W * M ^ (1 / q) := by
  have hp : 0 < q := zero_lt_one.trans_le hq
  have he : 1 / q ≤ 1 := (div_le_one hp).mpr hq
  have hw0 : 0 ≤ W := zero_le_one.trans hw
  calc
    _ ≤ (W * M) ^ (1 / q) := Real.rpow_le_rpow hx h (by positivity)
    _ = W ^ (1 / q) * M ^ (1 / q) := Real.mul_rpow hw0 hm
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hw he)
      (Real.rpow_nonneg hm _)

theorem absorb {c q A B M : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hq : 1 ≤ q) (hq2 : q < 2)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hm : 0 ≤ M)
    (h : (1 - 1 / (16 / c ^ 2) ^ q) * A ≤ ((4 / c ^ 2) / (16 / c ^ 2) ^ q) * B +
      ((16 * (16 / c ^ 2) ^ 2 / c ^ 2) / (c / 4) ^ q) * M)
    (h' : (1 - 1 / (16 / c ^ 2) ^ q) * B ≤ ((4 / c ^ 2) / (16 / c ^ 2) ^ q) * A +
      ((16 * (16 / c ^ 2) ^ 2 / c ^ 2) / (c / 4) ^ q) * M) :
    A ^ (1 / q) + B ^ (1 / q) ≤ (2 * loss c) * M ^ (1 / q) := by
  have hl := scale_lower hc hc1
  have ht : 16 / c ^ 2 ≤ (16 / c ^ 2) ^ q :=
    Real.self_le_rpow_of_one_le (by linarith only [hl]) hq
  have hp : 0 < (16 / c ^ 2) ^ q := by positivity
  have hx : 1 / (16 / c ^ 2) ^ q ≤ 1 / 4 :=
    (div_le_iff₀ hp).mpr (by linarith only [hl, ht])
  have hy : (4 / c ^ 2) / (16 / c ^ 2) ^ q ≤ 1 / 4 := by
    apply (div_le_iff₀ hp).mpr
    calc
      _ = 1 / 4 * (16 / c ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht (by norm_num)
  have hbq : (c / 4) ^ 2 ≤ (c / 4) ^ q := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith only [hc1]) hq2.le
  have hz : (16 * (16 / c ^ 2) ^ 2 / c ^ 2) / (c / 4) ^ q ≤ loss c / 4 := by
    calc
      _ ≤ (16 * (16 / c ^ 2) ^ 2 / c ^ 2) / (c / 4) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hbq
      _ = _ := by unfold loss; ring
  have hs := add_coupled ha hb hm hx hy hz h h'
  have hw := loss_ge_one hc hc1
  have hA := root_bound hq ha hm hw ((le_add_of_nonneg_right hb).trans hs)
  have hB := root_bound hq hb hm hw ((le_add_of_nonneg_left ha).trans hs)
  rw [mul_assoc, two_mul]
  exact add_le_add hA hB

end Pisier.Transfer
