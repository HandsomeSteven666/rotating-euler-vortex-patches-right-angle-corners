import VortexM2.NewtonBall
import Mathlib.Data.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace VortexM2
open scoped BigOperators

/-- Exact displacement from the old center plus the recentered radius. -/
noncomputable def oldCenterTotalRadius : ℝ := 66 / 10000000000

theorem oldCenterTotalRadius_log_upper :
    1 - Real.log oldCenterTotalRadius < (1983619618792 : ℝ) / 100000000000 := by
  let b : ℝ := 1883619618792 / 100000000000
  let x : ℝ := b / 32
  let s : ℝ := ∑ i ∈ Finset.range 18, x^i / i.factorial
  have hx : 0 ≤ x := by norm_num [x,b]
  have hs : 0 ≤ s := Finset.sum_nonneg (fun _ _ => by positivity)
  have hse : s ≤ Real.exp x := Real.sum_le_exp_of_nonneg hx 18
  have hp : s^32 ≤ Real.exp b := by
    have H := pow_le_pow_left₀ hs hse 32
    rw [← Real.exp_nat_mul] at H
    norm_num only [Nat.cast_ofNat] at H
    rw [show b = (235452452349 : ℝ)/12500000000 by norm_num [b]]
    exact H
  have hL : 1 / oldCenterTotalRadius < s^32 := by
    norm_num [oldCenterTotalRadius,s,x,b,Finset.sum_range_succ,Nat.factorial_succ]
  have hlog : Real.log (1/oldCenterTotalRadius) < b :=
    (Real.log_lt_iff_lt_exp (by norm_num [oldCenterTotalRadius])).2 (hL.trans_le hp)
  rw [Real.log_div one_ne_zero (by norm_num [oldCenterTotalRadius]),Real.log_one,zero_sub] at hlog
  dsimp [b] at hlog
  linarith

theorem top_scalar_contraction_bound {Γ Z : ℝ}
    (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ preconditionerCap)
    (hZ : Z ≤ 8548597254964 / 10000000000000) :
    Z + Γ*750*oldCenterTotalRadius*(1-Real.log oldCenterTotalRadius) < contractionCap := by
  have hL := oldCenterTotalRadius_log_upper
  have hΓco : 0 ≤ Γ*750*oldCenterTotalRadius := by unfold oldCenterTotalRadius; positivity
  have hM := mul_le_mul_of_nonneg_left hL.le hΓco
  have hPc : (0:ℝ) ≤ (750*oldCenterTotalRadius)*((1983619618792:ℝ)/100000000000) := by
    norm_num [oldCenterTotalRadius]
  have hG := mul_le_mul_of_nonneg_right hΓ hPc
  have hLast : (8548597254964:ℝ)/10000000000000 +
      preconditionerCap*(750*oldCenterTotalRadius)*((1983619618792:ℝ)/100000000000) < contractionCap := by
    norm_num [preconditionerCap,contractionCap,oldCenterTotalRadius]
  linarith only [hZ,hM,hG,hLast]

#print axioms oldCenterTotalRadius_log_upper
#print axioms top_scalar_contraction_bound
end VortexM2

namespace VortexM2

theorem m2_preconditioner_quotient_cap {S a : ℝ}
    (hS : S ≤ 21602158450682189 / 1000000000000000)
    (ha : 22806685388786718 / 1000000000000000000 ≤ a) :
    S/a < preconditionerCap := by
  have hp : (0:ℝ) < preconditionerCap := by norm_num [preconditionerCap]
  have hap : (0:ℝ) < a := lt_of_lt_of_le (by norm_num) ha
  apply (div_lt_iff₀ hap).2
  have H := mul_le_mul_of_nonneg_left ha hp.le
  have hB : (21602158450682189 : ℝ)/1000000000000000 <
      preconditionerCap*(22806685388786718/1000000000000000000) := by
    norm_num [preconditionerCap]
  exact (hS.trans_lt hB).trans_le H

/-- Scalar residual correction after analytic bounds on the base profile. -/
theorem m2_corrected_baseline_scalar {ZT Γ β Y0 : ℝ}
    (hZT : ZT ≤ 854852419499551741 / 1000000000000000000)
    (hΓ : Γ≤preconditionerCap)
    (hβ0 : 0≤β) (hβ : β ≤ 3141592653589793239 / 1000000000000000000)
    (hY0 : 0≤Y0) (hY : Y0 ≤ 2455243848902596 / 1000000000000000000000000) :
    ZT+Γ*β*Y0 < 8548597254964 / 10000000000000 := by
  have hΓβ := mul_le_mul hΓ hβ hβ0 (by norm_num [preconditionerCap])
  have h := mul_le_mul hΓβ hY hY0 (by norm_num [preconditionerCap])
  have H := add_le_add hZT h
  exact H.trans_lt (by norm_num [preconditionerCap])

#print axioms m2_preconditioner_quotient_cap
#print axioms m2_corrected_baseline_scalar
end VortexM2
