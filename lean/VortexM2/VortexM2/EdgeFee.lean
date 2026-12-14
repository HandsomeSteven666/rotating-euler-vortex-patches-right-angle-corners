import VortexM2.EdgeUpperNear

open Set MeasureTheory Filter
namespace VortexM2.Edge
open Sector Band Wedge Vertical
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

def farFee (d t y : ℝ) := 2*d^2*((y-t)⁻¹-y⁻¹) + d^3/4*((y-t)^2)⁻¹
def discount (d t y : ℝ) := (Ioc (t+d) endY).indicator (fun z => 39/100*d^2*z⁻¹) y +
  (Ioc endY (1/5)).indicator (fun z => 28/100*d^2*z⁻¹) y

theorem due (hm : 5 ≤ m) (hg : G ∈ Cell.band m) (hd : d ∈ Zone)
    (ht : largeT d t) (hy : y ∈ Ioc 0 (8/5)) (hh : t+d < y) :
    discount d t y ≤ (t^2-d^2)*(weight m y*curvature (cutHeight G y) y) := by
  have hp := hd.1
  have hy' := hy.1
  have he : 416/1000*d^2 ≤ t^2-d^2 := by
    linarith only [pow_le_pow_left₀ (by positivity) ht.1 2,sq_nonneg d]
  unfold discount
  rcases le_or_gt y endY with h|h
  · rw [indicator_of_mem (show y ∈ Ioc (t+d) endY from ⟨hh,h⟩),
      indicator_of_not_mem (show y ∉ Ioc endY (1/5) from fun e => e.1.not_le h),add_zero]
    have hu := price hm hg ⟨hy.1,h⟩
    linarith only [mul_le_mul he hu (by positivity) (le_trans (by positivity) he),
      mul_nonneg (sq_nonneg d) (inv_pos.mpr hy').le]
  rw [indicator_of_not_mem (show y ∉ Ioc (t+d) endY from fun e => h.not_le e.2),zero_add]
  rcases le_or_gt y (1/5) with h'|h'
  · rw [indicator_of_mem (show y ∈ Ioc endY (1/5) from ⟨h,h'⟩)]
    have hu := wide_price hm hg ⟨hy.1,h'⟩
    linarith only [mul_le_mul he hu (by positivity) (le_trans (by positivity) he),
      mul_nonneg (sq_nonneg d) (inv_pos.mpr hy').le]
  rw [indicator_of_not_mem (show y ∉ Ioc endY (1/5) from fun e => h'.not_le e.2)]
  exact mul_nonneg (le_trans (by positivity) he)
    (mul_nonneg (wpos m y).le (kn (layer_cut m hg.2 t y).1 hy.1))

theorem later (hm : 5 ≤ m) (hg : G ∈ Cell.band m) (hd : d ∈ Zone)
    (ht : largeT d t) (hy : y ∈ Ioc 0 (8/5)) (hh : t+d < y) :
    layerNet m G d t y ≤ farFee d t y - discount d t y := by
  have hr := (layer_cut m hg.2 t y).1
  have hp := hd.1
  have ht0 := (bounds hd ht).1
  have hv : 0 < y-t := by linarith
  have hvy : y-t ≤ y := sub_le_self _ ht0.le
  have h1 := distant hr hd ⟨hv,hvy.trans hy.2⟩ (by linarith)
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
  linarith only [mul_le_mul_of_nonneg_left hl (wpos m y).le,due hm hg hd ht hy hh,
    mul_le_mul_of_nonneg_right (weight_le m hy.1.le) h4]

end
end VortexM2.Edge
