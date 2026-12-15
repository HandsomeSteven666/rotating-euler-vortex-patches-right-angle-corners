import VortexM2.ContactArcRise
import VortexM2.ContactArcEarly

open Set MeasureTheory Filter
namespace VortexM2.ContactArc
open Sector Band Wedge Vertical Edge
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

def payment (d y : ℝ) := (Ioc (start d) endY).indicator (fun z => 169/500*d^2*z⁻¹) y +
  (Ioc endY (1/5)).indicator (fun z => 302/1000*d^2*z⁻¹) y +
  (Ioc (1/5) (1/2)).indicator (fun z => 187/1000*d^2*z⁻¹) y

theorem reward (hg : G ∈ Cell.band m) (hd : d ∈ Arc.Inner) (ht : smallT d t)
    (hy : start d ≤ y) (h3 : a*y⁻¹ ≤ weight m y*curvature (cutHeight G y) y)
    (ha : 0 ≤ a) (hb : b ≤ 999/1000*(9/25)*a) :
    b*d^2*y⁻¹ ≤ weight m y*(gainA (cutHeight G y) (y-t) d -
      gainA (cutHeight G y) (y-t) t) := by
  have hp : 0 < y := by unfold start at hy; linarith [hd.1]
  have h1 : 999/1000 ≤ 1-d^2 := by nlinarith [hd.1,hd.2]
  have h2 : 9/25*d^2 ≤ d^2-t^2 := by
    linarith only [pow_le_pow_left₀ (short_height hd ht).1.le ht.2 2]
  have h4 := mul_le_mul h1 h2 (by positivity) (by linarith)
  have h5 := mul_le_mul h4 h3 (by positivity) (le_trans (by positivity) h4)
  linarith only [h5,mul_le_mul_of_nonneg_left
    (positive_gap hd ht hy (layer_cut m hg.2 t y).1) (wpos m y).le,
    mul_le_mul_of_nonneg_right hb (mul_nonneg (sq_nonneg d) (inv_pos.mpr hp).le)]

theorem payment_bound (hm : 5 ≤ m) (hg : G ∈ Cell.band m) (hd : d ∈ Arc.Inner)
    (ht : smallT d t) (h : t < y) :
    payment d y ≤ weight m y*(gainA (cutHeight G y) (y-t) d -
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
    exact reward hg hd ht hh.1.le (price hm hg ⟨hy,hh.2⟩) (by norm_num) (by norm_num)
  rw [indicator_of_not_mem hh,zero_add]
  by_cases hf : y ∈ Ioc endY (1/5)
  · rw [indicator_of_mem hf,indicator_of_not_mem (show y ∉ Ioc (1/5) (1/2) from
      fun hi => hi.1.not_le hf.2),add_zero]
    exact reward hg hd ht (hs.trans hf.1.le) (mid_price hm hg ⟨hy,hf.2⟩)
      (by norm_num) (by norm_num)
  rw [indicator_of_not_mem hf,zero_add]
  by_cases hi : y ∈ Ioc (1/5) (1/2)
  · rw [indicator_of_mem hi]
    exact reward hg hd ht (hs.trans (he.trans hi.1.le)) (half_price hm hg ⟨hy,hi.2⟩)
      (by norm_num) (by norm_num)
  rw [indicator_of_not_mem hi]
  exact mul_nonneg (wpos m y).le (sub_nonneg.mpr (gain_mono hr (sub_pos.mpr h)
    ⟨ht'.1.le,ht'.2.trans (Arc.phase hd).2⟩ ⟨hd.1.le,(Arc.phase hd).2⟩ ht'.2))

end
end VortexM2.ContactArc
