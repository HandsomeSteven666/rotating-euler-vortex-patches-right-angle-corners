import VortexM2.ContactArcReward

open Set MeasureTheory Filter
namespace VortexM2.ContactArc
open Sector Band Wedge Vertical Edge
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

def minor (d t y : ℝ) := payment d y + frontBound t y - 7*d^3

theorem minor_le (hm : 5 ≤ m) (hg : G ∈ Cell.band m) (hd : d ∈ Arc.Inner)
    (ht : smallT d t) (hy : 0 < y) (hne : y ≠ t) :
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
  have hf : frontBound t y = 0 := by
    unfold frontBound tariff clip
    rw [indicator_of_not_mem (show y ∉ Ioc 0 t from fun e => h.not_le e.2),
      indicator_of_not_mem (show y ∉ Ioc 0 (t/2) from fun e => by linarith [e.2]),
      indicator_of_not_mem (show y ∉ Ioc (t/2) t from fun e => h.not_le e.2),
      zero_add,sub_zero]
  rw [hf,layerNet,net,abs_of_neg (sub_neg.mpr h),neg_sub]
  linarith only [payment_bound hm hg hd ht h,
    mul_le_mul_of_nonneg_left (debit_compare hr hd ht' h) (wpos m y).le,
    mul_le_mul_of_nonneg_right (weight_le m hy.le) (pow_nonneg hp.le 3)]

end
end VortexM2.ContactArc
