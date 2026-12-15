import VortexM2.ContactArcBodyLog
import VortexM2.ContactArcSaving

open Set MeasureTheory Filter
namespace VortexM2.ContactArc
open Sector Band Wedge Vertical Edge
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

def bodyGain (d t y : ℝ) :=
  (Ioc t (t+d)).indicator (fun z => crest d (z-t)) y +
  (Ioc (t+d) endY).indicator (fun z => d^2*(z-t)⁻¹) y

def bodyPart (d t y : ℝ) := bodyGain d t y - (Ioc t endY).indicator (bodyCost t) y

theorem body_net (hm : 5 ≤ m) (hg : G ∈ Cell.band m) (hd : d ∈ Arc.Inner)
    (ht : Tall m d t) (hy : y ∈ Ioc t endY) :
    layerNet m G d t y ≤ bodyPart d t y := by
  have hr := (layer_cut m hg.2 t y).1
  have hp := (tall_bounds hd ht).1
  have hv := sub_pos.mpr hy.1
  have hy' := (hp.trans hy.1).le
  rw [bodyPart,indicator_of_mem hy,layerNet,net,abs_of_neg (sub_neg.mpr hy.1),neg_sub,mul_sub]
  refine sub_le_sub ?_ (body_cost hm hg hp hy)
  unfold bodyGain
  rcases le_or_gt y (t+d) with h|h
  · rw [indicator_of_mem (show y ∈ Ioc t (t+d) from ⟨hy.1,h⟩),
      indicator_of_not_mem (show y ∉ Ioc (t+d) endY from fun e => e.1.not_le h),add_zero]
    exact capped_gain hr hd hv hy'
  rw [indicator_of_not_mem (show y ∉ Ioc t (t+d) from fun e => h.not_le e.2),
    indicator_of_mem (show y ∈ Ioc (t+d) endY from ⟨h,hy.2⟩),zero_add,← div_eq_mul_inv]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr
    (maximum hr ⟨hd.1.le,(Arc.phase hd).2⟩ hv)) (weight_le m hy')).trans
      (mild hr (Arc.phase hd) hv)

theorem gain_integral (hd : d ∈ Arc.Inner) (ht : Tall m d t) :
    Integrable (bodyGain d t) (heightMeasure (8/5)) ∧
    (∫ y, bodyGain d t y ∂heightMeasure (8/5)) ≤
      (12/5-17/64)*d^2 + d^2*(Real.log (endY/t)+1/5) := by
  have h := tall_bounds hd ht
  have hp := h.1
  have hu : 0 < endY-t := by linarith [h.2.2.1,hd.1]
  obtain ⟨i,hi⟩ := crest_int hd.1 le_rfl
  have l : IntervalIntegrable (fun y => crest d (y-t)) volume t (t+d) := by
    simpa only [zero_add,add_comm d t] using i.comp_sub_right t
  obtain ⟨ia,ha⟩ := crop hp.le (le_add_of_nonneg_right hd.1.le) h.2.2.2 l
  have j := ((Tip.powers hd.1 hu).1.const_mul (d^2)).comp_sub_right t
  rw [add_comm d t,sub_add_cancel] at j
  obtain ⟨ib,hb⟩ := crop (add_pos hp hd.1).le h.2.2.1 (by norm_num [endY]) j
  refine ⟨ia.add ib,?_⟩
  unfold bodyGain
  rw [integral_add ia ib,ha,hb,intervalIntegral.integral_comp_sub_right,sub_self,
    add_sub_cancel_left,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right,add_sub_cancel_left,integral_inv_of_pos hd.1 hu]
  linarith only [hi,mul_le_mul_of_nonneg_left (ratio_log hd ht) (sq_nonneg d)]

theorem middle_integral (hd : d ∈ Arc.Inner) (ht : Tall m d t) :
    Integrable (bodyPart d t) (heightMeasure (8/5)) ∧
    (∫ y, bodyPart d t y ∂heightMeasure (8/5)) ≤
      (13/5-17/64)*d^2 - (94/100*t^2-d^2)*(41/10) - 153/1000*t^2 := by
  obtain ⟨ia,ha⟩ := gain_integral hd ht
  obtain ⟨ib,hb⟩ := body_integral hd ht
  have hp := hd.1
  have hh : 237/200*d ≤ t := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hp.le) ht.1
    unfold minTop
    split <;> norm_num
  have hf : 0 ≤ 94/100*t^2-d^2 := by
    linarith only [pow_le_pow_left₀ (by positivity) hh 2,sq_nonneg d]
  refine ⟨ia.sub ib,?_⟩
  unfold bodyPart
  rw [integral_sub ia ib]
  linarith only [ha,hb,mul_le_mul_of_nonneg_left (main_log hd ht) hf]

end
end VortexM2.ContactArc
