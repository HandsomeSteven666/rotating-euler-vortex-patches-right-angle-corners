import VortexM2.SharpEarly

open Set MeasureTheory Filter
namespace VortexM2.Sharp
open Sector Band Wedge Vertical Edge ContactArc
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

def margin (d t : ℝ) := 999/1000*(d^2-t^2)

def payment (d t y : ℝ) := (Ioc (start d) endY).indicator (fun z => 94/100*margin d t*z⁻¹) y +
  (Ioc endY (1/5)).indicator (fun z => 84/100*margin d t*z⁻¹) y +
  (Ioc (1/5) (1/2)).indicator (fun z => 52/100*margin d t*z⁻¹) y

theorem reward (hg : G ∈ Cell.band m) (hd : d ∈ Span) (ht : LowRange d t)
    (hy : start d ≤ y) (h3 : a*y⁻¹ ≤ weight m y*curvature (cutHeight G y) y)
    (ha : 0 ≤ a) :
    a*margin d t*y⁻¹ ≤ weight m y*(gainA (cutHeight G y) (y-t) d -
      gainA (cutHeight G y) (y-t) t) := by
  have hp : 0 < y := by unfold start at hy; linarith [hd.1]
  have h1 : 999/1000 ≤ 1-d^2 := by nlinarith [hd.1,hd.2]
  have h2 := sub_nonneg.mpr (pow_le_pow_left₀ (short_height hd ht).1.le (short_height hd ht).2 2)
  have h4 := mul_le_mul_of_nonneg_right h1 h2
  have h5 := mul_le_mul h4 h3 (by positivity) (le_trans (mul_nonneg (by norm_num) h2) h4)
  unfold margin
  linarith only [h5,mul_le_mul_of_nonneg_left
    (positive_gap hd ht hy (layer_cut m hg.2 t y).1) (wpos m y).le]

theorem payment_bound (hm : 5 ≤ m) (hg : G ∈ Cell.band m) (hd : d ∈ Span)
    (ht : LowRange d t) (h : t < y) :
    payment d t y ≤ weight m y*(gainA (cutHeight G y) (y-t) d -
      gainA (cutHeight G y) (y-t) t) := by
  have ht' := short_height hd ht
  have hy := ht'.1.trans h
  have hr := (layer_cut m hg.2 t y).1
  have hs : start d ≤ endY := by unfold start endY; linarith [hd.2]
  have he : endY ≤ 1/5 := by norm_num [endY]
  unfold payment
  by_cases hh : y ∈ Ioc (start d) endY
  · rw [indicator_of_mem hh,indicator_of_not_mem (show y ∉ Ioc endY (1/5) from
      fun hf => hf.1.not_le hh.2),indicator_of_not_mem (show y ∉ Ioc (1/5) (1/2) from
      fun hf => hf.1.not_le (hh.2.trans he)),add_zero,add_zero]
    exact reward hg hd ht hh.1.le (price hm hg ⟨hy,hh.2⟩) (by norm_num)
  rw [indicator_of_not_mem hh,zero_add]
  by_cases hf : y ∈ Ioc endY (1/5)
  · rw [indicator_of_mem hf,indicator_of_not_mem (show y ∉ Ioc (1/5) (1/2) from
      fun hi => hi.1.not_le hf.2),add_zero]
    exact reward hg hd ht (hs.trans hf.1.le) (mid_price hm hg ⟨hy,hf.2⟩)
      (by norm_num)
  rw [indicator_of_not_mem hf,zero_add]
  by_cases hi : y ∈ Ioc (1/5) (1/2)
  · rw [indicator_of_mem hi]
    exact reward hg hd ht (hs.trans (he.trans hi.1.le)) (half_price hm hg ⟨hy,hi.2⟩)
      (by norm_num)
  rw [indicator_of_not_mem hi]
  exact mul_nonneg (wpos m y).le (sub_nonneg.mpr (gain_mono hr (sub_pos.mpr h)
    ⟨ht'.1.le,ht'.2.trans (phase hd).2⟩ ⟨hd.1.le,(phase hd).2⟩ ht'.2))

def minor (d t y : ℝ) := payment d t y + frontPart t y - 7*d^3

theorem minor_le (hm : 5 ≤ m) (hg : G ∈ Cell.band m) (hd : d ∈ Span)
    (ht : LowRange d t) (hy : 0 < y) (hne : y ≠ t) :
    minor d t y ≤ layerNet m G d t y := by
  have hr := (layer_cut m hg.2 t y).1
  have ht' := short_height hd ht
  have hp := hd.1
  unfold minor
  rcases lt_or_gt_of_ne hne with h|h
  · rw [payment,indicator_of_not_mem (show y ∉ Ioc (start d) endY from fun he => by
      have hx := he.1; unfold start at hx; linarith [ht'.2])]
    rw [indicator_of_not_mem (show y ∉ Ioc endY (1/5) from fun he => by
      have hx := he.1; unfold endY at hx; linarith [ht'.2,hd.2])]
    rw [indicator_of_not_mem (show y ∉ Ioc (1/5) (1/2) from fun he => by
      linarith [he.1,ht'.2,hd.2])]
    linarith only [early_net hm hg hd ht hy h,pow_nonneg hp.le 3]
  have hf : frontPart t y = 0 := by
    unfold frontPart frontBound tariff clip
    rw [indicator_of_not_mem (show y ∉ Ioc 0 t from fun e => h.not_le e.2),
      indicator_of_not_mem (show y ∉ Ioc 0 (t/2) from fun e => by linarith [e.2]),
      indicator_of_not_mem (show y ∉ Ioc (t/2) t from fun e => h.not_le e.2),
      zero_add,sub_zero,indicator_of_not_mem (show y ∉ Ioc 0 t from fun e => h.not_le e.2),
      sub_zero]
  rw [hf,layerNet,net,abs_of_neg (sub_neg.mpr h),neg_sub]
  linarith only [payment_bound hm hg hd ht h,
    mul_le_mul_of_nonneg_left (debit_compare hr hd ht' h) (wpos m y).le,
    mul_le_mul_of_nonneg_right (weight_le m hy.le) (pow_nonneg hp.le 3)]

end
end VortexM2.Sharp
