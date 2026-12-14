import VortexM2.WedgeLower

open Set MeasureTheory Filter
namespace VortexM2.Wedge
open Vertical Band Source Sector
noncomputable section
variable {m : ℕ} {M d r x y t v a b k R : ℝ} {G : ℝ → ℝ}

def wedge (m : ℕ) (t y : ℝ) := weight m y*t - weight m y*y

def top (m : ℕ) (t y : ℝ) :=
  clip (2*t) (fun _ => t/20) y + clip (t/100) (fun _ => 4*Real.pi*t) y -
    clip t (fun z => 4*Real.pi*wedge m t z) y

theorem top_front (m : ℕ) (hr : r ∈ Icc 0 Real.pi) (hd : d ∈ Ioc 0 Real.pi)
    (hd' : 1000000*d ≤ t) (ht : t ≤ 6) (hy : 0 < y) (hh : y < t) (hrd : r ≤ d) :
    weight m y*net r d t y ≤ top m t y := by
  have hw := wpos m y
  have hw' := weight_le m hy.le
  have ht0 := hy.trans hh
  have hg := crude hr hd (sub_pos.mpr hh)
  have hu := (front hr hy hh).1
  have hx := mul_nonneg (show 0 ≤ 2*(t-y) by linarith) (jbound hr 0 hy).1
  have hv : weight m y*gainA r (t-y) d ≤ t/100 :=
    (mul_le_mul_of_nonneg_left hg hw.le).trans
      (by linarith only [hd',hd.1,mul_le_mul_of_nonneg_right hw' (show 0 ≤ 22*d by linarith [hd.1])])
  unfold top clip
  rw [indicator_of_mem (show y ∈ Ioc 0 (2*t) from ⟨hy,by linarith⟩),
    indicator_of_mem (show y ∈ Ioc 0 t from ⟨hy,hh.le⟩),net,abs_of_pos (sub_pos.mpr hh),wedge]
  rcases le_or_gt y (t/100) with h|h
  · rw [indicator_of_mem (show y ∈ Ioc 0 (t/100) from ⟨hy,h⟩)]
    linarith only [hv,ht0,mul_nonneg hw.le (hx.trans hu),
      mul_le_mul_of_nonneg_right hw' (show 0 ≤ 4*Real.pi*t by positivity),
      mul_pos (mul_pos Real.pi_pos hw) hy]
  rw [indicator_of_not_mem (show y ∉ Ioc 0 (t/100) from fun h' => h.not_le h'.2)]
  have hj := enough hr ⟨hy,hh.le.trans ht⟩ (by linarith) hd' hrd
  have hl := (mul_le_mul_of_nonneg_left hj (by linarith : 0 ≤ 2*(t-y))).trans hu
  linarith only [hv,mul_le_mul_of_nonneg_left hl hw.le,
    mul_le_mul_of_nonneg_right hw' ht0.le,mul_pos hw hy,ht0]

theorem top_bound (m : ℕ) (hd : d ∈ Ioc 0 Real.pi) (hd' : 1000000*d ≤ t)
    (ht : t ≤ 6) (hg : Monotone G) (h : Cut G d t)
    (hy : y ∈ Ioc 0 12) (hne : y ≠ t) : layerNet m G d t y ≤ top m t y := by
  have hr := (layer_cut m hg t y).1
  have ht0 : 0 < t := by linarith [hd.1]
  unfold layerNet
  rcases lt_or_gt_of_ne hne with hh|hh
  · exact top_front m hr hd hd' ht hy.1 hh (below hd h hh)
  have hw := wpos m y
  unfold top clip
  rw [indicator_of_not_mem (show y ∉ Ioc 0 (t/100) from fun h' => by linarith [h'.2]),
    indicator_of_not_mem (show y ∉ Ioc 0 t from fun h' => hh.not_le h'.2),add_zero,sub_zero]
  rcases le_or_gt y (2*t) with he|he
  · rw [indicator_of_mem (show y ∈ Ioc 0 (2*t) from ⟨hy.1,he⟩),net,abs_of_neg (sub_neg.mpr hh),neg_sub]
    have hl := mul_nonneg (show 0 ≤ t^2/2 by positivity) (kn hr hy.1)
    have hu := (mul_le_mul_of_nonneg_left (crude hr hd (sub_pos.mpr hh)) hw.le).trans
      (mul_le_of_le_one_left (by linarith [hd.1]) (weight_le m hy.1.le))
    linarith only [hu,hd',hd.1,mul_nonneg hw.le (hl.trans (back hr ht0 hh).1)]
  rw [indicator_of_not_mem (show y ∉ Ioc 0 (2*t) from fun h' => he.not_le h'.2)]
  exact mul_nonpos_of_nonneg_of_nonpos hw.le (deep_right hr hd ht0 hd' hy he.le)
#print axioms top_bound

end
end VortexM2.Wedge
