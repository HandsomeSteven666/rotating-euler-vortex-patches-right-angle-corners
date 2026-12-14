import VortexM2.EdgeFarIntegral

open Set MeasureTheory Filter
namespace VortexM2.Edge
open Sector Band Wedge Vertical
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

def upper (d t y : ℝ) :=
  clip t (fun z => first d (t-z)) y +
  (Ioc t (t+d)).indicator (fun z => second d (z-t)) y +
  (Ioc (t+d) (8/5)).indicator (farFee d t) y - discount d t y

theorem majorant (hm : 5 ≤ m) (hg : G ∈ Cell.band m) (hd : d ∈ Zone)
    (ht : largeT d t) (hy : y ∈ Ioc 0 (8/5)) (hne : y ≠ t) :
    layerNet m G d t y ≤ upper d t y := by
  have hp := hd.1
  have he : y ≤ t+d → discount d t y = 0 :=
    fun h => by
      rw [discount,indicator_of_not_mem (show y ∉ Ioc (t+d) endY from fun e => e.1.not_le h),
        indicator_of_not_mem (show y ∉ Ioc endY (1/5) from
          fun e => e.1.not_le (h.trans (bounds hd ht).2.2.1)),zero_add]
  unfold upper clip
  rcases lt_or_gt_of_ne hne with h|h
  · rw [indicator_of_mem (show y ∈ Ioc 0 t from ⟨hy.1,h.le⟩),
      indicator_of_not_mem (show y ∉ Ioc t (t+d) from fun e => h.not_le e.1.le),
      indicator_of_not_mem (show y ∉ Ioc (t+d) (8/5) from fun e => by linarith [e.1]),
      he (by linarith),add_zero,add_zero,sub_zero]
    exact before hm hg hd ht hy.1 h
  rw [indicator_of_not_mem (show y ∉ Ioc 0 t from fun e => h.not_le e.2),zero_add]
  rcases le_or_gt y (t+d) with h'|h'
  · rw [indicator_of_mem (show y ∈ Ioc t (t+d) from ⟨h,h'⟩),
      indicator_of_not_mem (show y ∉ Ioc (t+d) (8/5) from fun e => e.1.not_le h'),
      he h',add_zero,sub_zero]
    exact between hm hg hd ht h h'
  rw [indicator_of_not_mem (show y ∉ Ioc t (t+d) from fun e => h'.not_le e.2),
    indicator_of_mem (show y ∈ Ioc (t+d) (8/5) from ⟨h',hy.2⟩),zero_add]
  exact later hm hg hd ht hy h'

theorem negative (hd : d ∈ Zone) (ht : largeT d t) :
    Integrable (upper d t) (heightMeasure (8/5)) ∧
    (∫ y, upper d t y ∂heightMeasure (8/5)) < -(17/10)*t^2 := by
  obtain ⟨ia,ha⟩ := first_int hd ht
  obtain ⟨ib,hb⟩ := second_int hd ht
  obtain ⟨ic,hc⟩ := far_int hd ht
  obtain ⟨ie,he⟩ := discount_int hd ht
  have hp := hd.1
  have hi := ia.add'' ib
  have hj := hi.add'' ic
  refine ⟨hj.sub ie,?_⟩
  unfold upper
  rw [integral_sub hj ie,integral_add hi ic,integral_add ia ib]
  linarith only [ha,hb,hc,he,mul_le_mul_of_nonneg_left ht.1 hp.le,
    pow_le_pow_left₀ hp.le (bounds hd ht).2.1 2,sq_pos_of_pos hp]

end
end VortexM2.Edge
