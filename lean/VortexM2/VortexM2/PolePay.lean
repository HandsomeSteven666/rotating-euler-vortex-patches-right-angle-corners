import VortexM2.PoleFold
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

open Set MeasureTheory Filter
namespace VortexM2.Pole
open Sector Low Ceiling
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

set_option maxHeartbeats 900000

def coefA (x : ℝ) := (1037/500) + (-389/250)*x^1 + (597/1000)*x^2 + (-47/200)*x^3 + (523/10000)*x^4 + (-69/8000)*x^5 + (-19/112000)*x^6
def coefB (x : ℝ) := (0) + (-643977/250000)*x^1 + (144319/125000)*x^2 + (-151313/750000)*x^3 + (-4387/100000)*x^4 + (62893/1250000)*x^5 + (-343103/12000000)*x^6 + (3027613/392000000)*x^7 + (-8487/6400000)*x^8 + (-779/28800000)*x^9

def primitive (x : ℝ) := coefA x*(x*Real.log x)+coefB x

theorem dpay (hx : 0 < x) : HasDerivAt primitive (pay x) x := by
  have i := (((((((hasDerivAt_const x (1037/500:ℝ)).add ((hasDerivAt_pow 1 x).const_mul (-389/250:ℝ))).add ((hasDerivAt_pow 2 x).const_mul (597/1000:ℝ))).add ((hasDerivAt_pow 3 x).const_mul (-47/200:ℝ))).add ((hasDerivAt_pow 4 x).const_mul (523/10000:ℝ))).add ((hasDerivAt_pow 5 x).const_mul (-69/8000:ℝ))).add ((hasDerivAt_pow 6 x).const_mul (-19/112000:ℝ)))
  have j := ((((((((((hasDerivAt_const x (0:ℝ)).add ((hasDerivAt_pow 1 x).const_mul (-643977/250000:ℝ))).add ((hasDerivAt_pow 2 x).const_mul (144319/125000:ℝ))).add ((hasDerivAt_pow 3 x).const_mul (-151313/750000:ℝ))).add ((hasDerivAt_pow 4 x).const_mul (-4387/100000:ℝ))).add ((hasDerivAt_pow 5 x).const_mul (62893/1250000:ℝ))).add ((hasDerivAt_pow 6 x).const_mul (-343103/12000000:ℝ))).add ((hasDerivAt_pow 7 x).const_mul (3027613/392000000:ℝ))).add ((hasDerivAt_pow 8 x).const_mul (-8487/6400000:ℝ))).add ((hasDerivAt_pow 9 x).const_mul (-779/28800000:ℝ)))
  unfold primitive coefA coefB
  convert (i.mul (Real.hasDerivAt_mul_log hx.ne')).add j using 1
  norm_num [pay,diff,heavy,light]
  ring

theorem payment :
    IntervalIntegrable pay volume 0 1 ∧
    (∫ x in (0:ℝ)..1, pay x) = -115639642561/70560000000 := by
  have hc : Continuous primitive := by
    unfold primitive
    apply Continuous.add
    · exact (by unfold coefA; fun_prop : Continuous coefA).mul Real.continuous_mul_log
    unfold coefB
    fun_prop
  have hd : Continuous diff := by unfold diff heavy light; fun_prop
  have h : IntervalIntegrable pay volume 0 1 :=
    (((intervalIntegral.intervalIntegrable_log'.sub (continuous_const.intervalIntegrable _ _)).add
      ((continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _)).const_mul 4).mul_continuousOn
        hd.continuousOn
  refine ⟨h,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc.continuousOn
    (fun _ hi => dpay hi.1) h]
  norm_num [primitive,coefA,coefB]

end
end VortexM2.Pole
