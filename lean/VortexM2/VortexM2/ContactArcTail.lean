import VortexM2.ContactArcDeep

open Set MeasureTheory Filter
namespace VortexM2.ContactArc
open Sector Band Wedge Vertical Edge
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

def tailFee (d t y : ℝ) := 27/10*d^3*((y-t)^2)⁻¹
def tailCost (d t y : ℝ) :=
  (Ioc endY (1/5)).indicator (fun z => 84/100*(t^2-d^2)*z⁻¹) y +
  (Ioc (1/5) (1/2)).indicator (fun z => 52/100*(t^2-d^2)*z⁻¹) y

theorem tail_fee (hd : d ∈ Arc.Inner) (ht : Tall m d t) (he : endY < y) :
    farFee d t y ≤ tailFee d t y := by
  have h := tall_bounds hd ht
  have hp := h.1
  have hv : 0 < y-t := by linarith [h.2.2.1,hd.1]
  have hy : 0 < y := by linarith
  have hv' : (y-t)⁻¹-y⁻¹ ≤ t*((y-t)^2)⁻¹ := by
    rw [show (y-t)⁻¹-y⁻¹=t/((y-t)*y) by field_simp,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hp.le (by positivity) (by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ hp.le) hv.le)
  unfold farFee tailFee
  linarith only [mul_le_mul_of_nonneg_left hv' (sq_nonneg d),
    mul_le_mul_of_nonneg_right ht.2 (by positivity : 0 ≤ d^2*((y-t)^2)⁻¹),
    mul_nonneg (pow_nonneg hd.1.le 3) (inv_pos.mpr (pow_pos hv 2)).le]

theorem tail_due (hm : 5 ≤ m) (hg : G ∈ Cell.band m) (hd : d ∈ Arc.Inner)
    (ht : Tall m d t) (he : endY < y) :
    tailCost d t y ≤ (t^2-d^2)*(weight m y*curvature (cutHeight G y) y) := by
  have hs := sub_nonneg.mpr (pow_le_pow_left₀ hd.1.le (tall_bounds hd ht).2.1 2)
  have hy : 0 < y := lt_trans (by norm_num [endY]) he
  unfold tailCost
  rcases le_or_gt y (1/5) with h|h
  · rw [indicator_of_mem (show y ∈ Ioc endY (1/5) from ⟨he,h⟩),
      indicator_of_not_mem (show y ∉ Ioc (1/5) (1/2) from fun e => e.1.not_le h),add_zero]
    linarith only [mul_le_mul_of_nonneg_left (mid_price hm hg ⟨hy,h⟩) hs]
  rw [indicator_of_not_mem (show y ∉ Ioc endY (1/5) from fun e => h.not_le e.2),zero_add]
  rcases le_or_gt y (1/2) with hu|hu
  · rw [indicator_of_mem (show y ∈ Ioc (1/5) (1/2) from ⟨h,hu⟩)]
    linarith only [mul_le_mul_of_nonneg_left (half_price hm hg ⟨hy,hu⟩) hs]
  rw [indicator_of_not_mem (show y ∉ Ioc (1/5) (1/2) from fun e => hu.not_le e.2)]
  exact mul_nonneg hs (mul_nonneg (wpos m y).le (kn (layer_cut m hg.2 t y).1 hy))

theorem tail_net (hm : 5 ≤ m) (hg : G ∈ Cell.band m) (hd : d ∈ Arc.Inner)
    (ht : Tall m d t) (hy : y ∈ Ioc 0 (8/5)) (he : endY < y) :
    layerNet m G d t y ≤ tailFee d t y - tailCost d t y := by
  have hh := lt_of_le_of_lt (tall_bounds hd ht).2.2.1 he
  have hr := (layer_cut m hg.2 t y).1
  have hp := hd.1
  have ht0 := (tall_bounds hd ht).1
  have hv : 0 < y-t := by linarith
  have hvy : y-t ≤ y := sub_le_self _ ht0.le
  have h1 := remote_gain hr hd ⟨hv,hvy.trans hy.2⟩ (by linarith)
  have h2 := variation (cutHeight G y) hv hvy
  have h3 := debit_min hr ht0 (by linarith : t < y)
  have h4 : 0 ≤ farFee d t y := by
    have hx := sub_nonneg.mpr (one_div_le_one_div_of_le hv hvy)
    rw [one_div,one_div] at hx
    unfold farFee
    positivity
  have hl : gainA (cutHeight G y) (y-t) d - loss (cutHeight G y) t y ≤
      farFee d t y - (t^2-d^2)*curvature (cutHeight G y) y := by
    unfold farFee
    linarith only [h1,h3,mul_le_mul_of_nonneg_left h2 (sq_nonneg d)]
  rw [layerNet,net,abs_of_neg (show t-y < 0 by linarith),neg_sub]
  linarith only [mul_le_mul_of_nonneg_left hl (wpos m y).le,tail_due hm hg hd ht he,tail_fee hd ht he,
    mul_le_mul_of_nonneg_right (weight_le m hy.1.le) h4]

end
end VortexM2.ContactArc
