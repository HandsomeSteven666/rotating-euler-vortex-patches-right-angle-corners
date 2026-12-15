import VortexM2.ContactArcSaving
import VortexM2.ContactArcRemainder

open Set MeasureTheory Filter
namespace VortexM2.ContactArc
open Sector Band Wedge Vertical Edge
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

theorem first_integral (m : ℕ) (ht : 0 < t) :
    IntervalIntegrable (firstCost m t) volume 0 t ∧
    (∫ y in (0:ℝ)..t, firstCost m t y) = (minMass m + 94/300)*t^2 := by
  let f (z : ℝ) := -(minMass m)*(t-z)^2 - 94/600/t*(t-2*z)^3
  have c : Continuous (firstCost m t) := by unfold firstCost; fun_prop
  have i := c.intervalIntegrable (μ := volume) 0 t
  refine ⟨i,?_⟩
  have hf (z : ℝ) : HasDerivAt f (firstCost m t z) z := by
    convert (((((hasDerivAt_id' z).const_sub t).pow 2).const_mul (-(minMass m))).sub
      (((((hasDerivAt_id' z).const_mul 2).const_sub t).pow 3).const_mul (94/600/t))) using 1
    unfold firstCost
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hf z) i]
  unfold f
  field_simp
  ring

def leftPart (m : ℕ) (d t y : ℝ) := crest d (t-y) - firstCost m t y

theorem left_integral (hd : d ∈ Arc.Inner) (ht : Tall m d t) :
    Integrable (clip t (leftPart m d t)) (heightMeasure (8/5)) ∧
    (∫ y, clip t (leftPart m d t) y ∂heightMeasure (8/5)) ≤
      (2-17/64)*d^2-d*t/5+(3/5-minMass m-94/300)*t^2 := by
  have h := tall_bounds hd ht
  obtain ⟨i,hi⟩ := crest_int hd.1 h.2.1
  obtain ⟨j,hj⟩ := first_integral m h.1
  have l : IntervalIntegrable (fun y => crest d (t-y)) volume 0 t := by
    simpa only [sub_zero,sub_self] using (i.comp_sub_left t).symm
  have k : IntervalIntegrable (leftPart m d t) volume 0 t := l.sub j
  obtain ⟨ia,ha⟩ := crop le_rfl h.1.le (by linarith [h.2.2.2,hd.1]) k
  refine ⟨ia,?_⟩
  rw [clip,ha]
  unfold leftPart
  rw [intervalIntegral.integral_sub l j,hj,intervalIntegral.integral_comp_sub_left,
    sub_self,sub_zero]
  linarith only [hi]

end
end VortexM2.ContactArc
