import VortexM2.SharpGain
import VortexM2.SharpRise

open Set MeasureTheory Filter
namespace VortexM2.Sharp
open Sector Band Wedge Vertical Edge ContactArc
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

theorem den_bound (hr : 82/100*y ≤ r) (hu : r ≤ 34/25*y)
    (hy : 0 < y) (hh : y < t) (ht : t ≤ 81/100*d) :
    y*denom r (t-y) d ≤ 1508/1000*r*d^2 := by
  have hp : 0 < r := lt_of_lt_of_le (by positivity) hr
  have h1 : y*r^2 ≤ 34/25*r*y^2 := by
    linarith only [mul_le_mul_of_nonneg_right hu (mul_nonneg hy.le hp.le)]
  have h2 : y*(t-y)^2 ≤ 34/25*r*(t-y)^2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hr,hy]) (sq_nonneg _)
  have h3 : y^2+(t-y)^2 ≤ (81/100*d)^2 := by
    linarith only [pow_le_pow_left₀ (hy.trans hh).le ht 2,mul_pos hy (sub_pos.mpr hh)]
  unfold denom
  linarith only [h1,h2,mul_le_mul_of_nonneg_left h3 hp.le,
    mul_le_mul_of_nonneg_right hr (sq_nonneg d),mul_nonneg hp.le (sq_nonneg d)]

theorem early_gain (hm : 5 ≤ m) (hg : G ∈ Cell.band m) (hd : d ∈ Span)
    (ht : LowRange d t) (hy : 0 < y) (hh : y < t) :
    131/100*y ≤ weight m y*gainA (cutHeight G y) (t-y) d := by
  have h : y ∈ Ioc 0 endY := ⟨hy,by unfold endY; linarith [ht.2,hd.2]⟩
  have hr := start_cut hg h
  have hu := (cut_range hg h).2
  have hv : t-y ∈ Ioc 0 (1/50) := ⟨sub_pos.mpr hh,by linarith [ht.2,hd.2]⟩
  have hx : cutHeight G y ∈ Icc 0 (1/50) := ⟨by linarith,by linarith [ht.2,hd.2]⟩
  have h1 := gain_min hx hv (show d ∈ Ioc 0 (1/50) from ⟨hd.1,by linarith [hd.2]⟩)
  have h2 := den_bound hr hu hy hh ht.2
  have h0 := hd.1
  have hp : 0 < denom (cutHeight G y) (t-y) d := by unfold denom; positivity
  apply le_of_mul_le_mul_left _ hp
  linarith only [h2,mul_le_mul (dense hm h) h1
    (mul_nonneg (mul_nonneg (by norm_num) hx.1) (sq_nonneg d)) (wpos m y).le,
    mul_nonneg hx.1 (sq_nonneg d)]

def frontPart (t y : ℝ) := frontBound t y - clip t (fun z => z/50) y

theorem early_net (hm : 5 ≤ m) (hg : G ∈ Cell.band m) (hd : d ∈ Span)
    (ht : LowRange d t) (hy : 0 < y) (hh : y < t) :
    frontPart t y ≤ layerNet m G d t y := by
  have h : y ∈ Ioc 0 endY := ⟨hy,by unfold endY; linarith [ht.2,hd.2]⟩
  rw [frontPart,frontBound,clip,clip,indicator_of_mem (show y ∈ Ioc 0 t from ⟨hy,hh.le⟩),
    indicator_of_mem (show y ∈ Ioc 0 t from ⟨hy,hh.le⟩),
    layerNet,net,abs_of_pos (sub_pos.mpr hh),mul_sub]
  linarith only [early_gain hm hg hd ht hy hh,tariff_bound hg h hh]

theorem front_cost (ht : t ∈ Ioc 0 (8/5)) :
    Integrable (frontPart t) (heightMeasure (8/5)) ∧
    -(4014/1000)*t^2 ≤ ∫ y, frontPart t y ∂heightMeasure (8/5) := by
  obtain ⟨i,he⟩ := front_integral ht
  obtain ⟨j,hj⟩ := clip_ok (continuous_id'.div_const 50) ht
  refine ⟨i.sub j,?_⟩
  unfold frontPart
  rw [integral_sub i j,hj,intervalIntegral.integral_div,integral_id]
  linarith only [he]

end
end VortexM2.Sharp
