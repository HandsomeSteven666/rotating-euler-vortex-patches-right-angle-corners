import VortexM2.ContactArcLeftIntegral
import VortexM2.ContactArcMiddle
import VortexM2.ContactArcTailIntegral

open Set MeasureTheory Filter
namespace VortexM2.ContactArc
open Sector Band Wedge Vertical Edge
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

def upperBound (m : ℕ) (d t y : ℝ) :=
  clip t (leftPart m d t) y + bodyPart d t y + tailPart d t y

theorem tail_zero (d t : ℝ) (he : y ≤ endY) : tailPart d t y = 0 := by
  unfold tailPart tailCost
  rw [indicator_of_not_mem (show y ∉ Ioc endY (8/5) from fun h => h.1.not_le he),
    indicator_of_not_mem (show y ∉ Ioc endY (1/5) from fun h => h.1.not_le he),
    indicator_of_not_mem (show y ∉ Ioc (1/5) (1/2) from
      fun h => h.1.not_le (he.trans (by norm_num [endY]))),zero_add,sub_zero]

theorem above_bound (hm : 5 ≤ m) (hg : G ∈ Cell.band m) (hd : d ∈ Arc.Inner)
    (ht : Tall m d t) (hy : y ∈ Ioc 0 (8/5)) (hne : y ≠ t) :
    layerNet m G d t y ≤ upperBound m d t y := by
  have h := tall_bounds hd ht
  have he := h.2.2.1
  have hu : t ≤ endY := by linarith [hd.1]
  unfold upperBound clip
  rcases lt_or_gt_of_ne hne with hx|hx
  · rw [indicator_of_mem (show y ∈ Ioc 0 t from ⟨hy.1,hx.le⟩),tail_zero d t (hx.le.trans hu),
      bodyPart,bodyGain,indicator_of_not_mem (show y ∉ Ioc t (t+d) from fun e => hx.not_le e.1.le),
      indicator_of_not_mem (show y ∉ Ioc (t+d) endY from fun e => by linarith [e.1,hd.1]),
      indicator_of_not_mem (show y ∉ Ioc t endY from fun e => hx.not_le e.1.le),
      zero_add,sub_zero,add_zero,add_zero,leftPart,layerNet,net,abs_of_pos (sub_pos.mpr hx),mul_sub]
    exact sub_le_sub (capped_gain (layer_cut m hg.2 t y).1 hd (sub_pos.mpr hx) hy.1.le)
      (first_cost hm hg hy.1 hx hu)
  rw [indicator_of_not_mem (show y ∉ Ioc 0 t from fun e => hx.not_le e.2),zero_add]
  rcases le_or_gt y endY with hl|hl
  · rw [tail_zero d t hl,add_zero]
    exact body_net hm hg hd ht ⟨hx,hl⟩
  rw [bodyPart,bodyGain,indicator_of_not_mem (show y ∉ Ioc t (t+d) from
      fun e => hl.not_le (e.2.trans he)),
    indicator_of_not_mem (show y ∉ Ioc (t+d) endY from fun e => hl.not_le e.2),
    indicator_of_not_mem (show y ∉ Ioc t endY from fun e => hl.not_le e.2),
    zero_add,sub_zero,zero_add,tailPart,
    indicator_of_mem (show y ∈ Ioc endY (8/5) from ⟨hl,hy.2⟩)]
  exact tail_net hm hg hd ht hy hl

end
end VortexM2.ContactArc
