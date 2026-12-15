import VortexM2.SharpDebit
import VortexM2.SharpFarIntegral

open Set MeasureTheory Filter
namespace VortexM2.Sharp
open Sector Band Wedge Vertical Edge ContactArc
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

def headPart (m : ℕ) (d t y : ℝ) := envelope d (t-y) - firstCost m t y
def core (d t y : ℝ) :=
  (Ioc t endY).indicator (fun z => envelope d (z-t)) y -
    (Ioc t endY).indicator (bodyCost t) y
def roof (m : ℕ) (d t y : ℝ) :=
  clip t (headPart m d t) y + core d t y + tailPart d t y

theorem roof_ok (hm : 5 ≤ m) (hg : G ∈ Cell.band m) (hd : d ∈ Span)
    (ht : High d t) (hy : y ∈ Ioc 0 (8/5)) (hne : y ≠ t) :
    layerNet m G d t y ≤ roof m d t y := by
  have h := bounds hd ht
  have hu : t ≤ endY := by linarith [hd.1,h.2.2.1]
  have hr := (layer_cut m hg.2 t y).1
  unfold roof clip core
  rcases lt_or_gt_of_ne hne with hx|hx
  · rw [indicator_of_mem (show y ∈ Ioc 0 t from ⟨hy.1,hx.le⟩),tail_zero d t (hx.le.trans hu),
      indicator_of_not_mem (show y ∉ Ioc t endY from fun e => hx.not_le e.1.le),
      indicator_of_not_mem (show y ∉ Ioc t endY from fun e => hx.not_le e.1.le),
      sub_zero,add_zero,add_zero,headPart,layerNet,net,abs_of_pos (sub_pos.mpr hx),mul_sub]
    exact sub_le_sub (weighted m hr (phase hd) (sub_pos.mpr hx) hy.1.le)
      (first_cost hm hg hy.1 hx hu)
  rw [indicator_of_not_mem (show y ∉ Ioc 0 t from fun e => hx.not_le e.2),zero_add]
  rcases le_or_gt y endY with hl|hl
  · have hf : y ∈ Ioc t endY := ⟨hx,hl⟩
    rw [tail_zero d t hl,add_zero,indicator_of_mem hf,indicator_of_mem hf,
      layerNet,net,abs_of_neg (sub_neg.mpr hx),neg_sub,mul_sub]
    exact sub_le_sub (weighted m hr (phase hd) (sub_pos.mpr hx) hy.1.le)
      (body_cost hm hg h.1 hf)
  rw [indicator_of_not_mem (show y ∉ Ioc t endY from fun e => hl.not_le e.2),
    indicator_of_not_mem (show y ∉ Ioc t endY from fun e => hl.not_le e.2),
    sub_zero,zero_add,tailPart,indicator_of_mem (show y ∈ Ioc endY (8/5) from ⟨hl,hy.2⟩)]
  exact tail_net hm hg hd ht hy hl

theorem head_integral (m : ℕ) (hd : d ∈ Span) (ht : High d t) :
    Integrable (clip t (headPart m d t)) (heightMeasure (8/5)) ∧
    (∫ y, clip t (headPart m d t) y ∂heightMeasure (8/5)) ≤
      (1883/1000+Real.log (t/d))*d^2 - (minMass m + 94/300)*t^2 := by
  have h := bounds hd ht
  obtain ⟨i,hi⟩ := cost hd.1 h.2.1
  obtain ⟨j,hj⟩ := first_integral m h.1
  have l : IntervalIntegrable (fun y => envelope d (t-y)) volume 0 t := by
    simpa only [sub_zero,sub_self] using (i.comp_sub_left t).symm
  have k : IntervalIntegrable (headPart m d t) volume 0 t := l.sub j
  obtain ⟨ia,ha⟩ := crop le_rfl h.1.le (by linarith [h.2.2.2,hd.1]) k
  refine ⟨ia,?_⟩
  rw [clip,ha]
  unfold headPart
  rw [intervalIntegral.integral_sub l j,hj,intervalIntegral.integral_comp_sub_left,
    sub_self,sub_zero]
  exact sub_le_sub hi le_rfl

theorem core_integral (hd : d ∈ Span) (ht : High d t) :
    Integrable (core d t) (heightMeasure (8/5)) ∧
    (∫ y, core d t y ∂heightMeasure (8/5)) ≤
      (1883/1000+Real.log ((endY-t)/d))*d^2 -
        (94/100*t^2*Real.log (endY/t)+13/100*t^2) := by
  have h := bounds hd ht
  obtain ⟨i,hi⟩ := cost hd.1 (show d ≤ endY-t by linarith [h.2.2.1])
  have l : IntervalIntegrable (fun y => envelope d (y-t)) volume t endY := by
    simpa only [zero_add,sub_add_cancel] using i.comp_sub_right t
  obtain ⟨ia,ha⟩ := crop h.1.le (by linarith [h.2.2.1,hd.1]) (by norm_num [endY]) l
  obtain ⟨j,hj⟩ := body_integral hd ht
  refine ⟨ia.sub j,?_⟩
  unfold core
  rw [integral_sub ia j,ha,intervalIntegral.integral_comp_sub_right,sub_self]
  exact sub_le_sub hi hj

end
end VortexM2.Sharp
