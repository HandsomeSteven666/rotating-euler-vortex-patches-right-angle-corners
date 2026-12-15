import VortexM2.SixMoment

open Set MeasureTheory Filter
namespace VortexM2.Six
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

def qUpper (x : ℝ) := (4282/10000) + (16645/10000)*x^1 + (-74081/10000)*x^2 + (593445/10000)*x^3 + (-1464354/10000)*x^4 + (1020454/10000)*x^5
def primUpper (x : ℝ) := (0) + (12846/10000)*x^1 + (49935/20000)*x^2 + (-222243/30000)*x^3 + (1780335/40000)*x^4 + (-4393062/50000)*x^5 + (3061362/60000)*x^6

def verifyUpperData : Wall.Poly := [15614,2597531,-63654967,620464057,-3251873168,10273267062,-20664195974,27086261392,-23096588782,12392562258,-3808713156,512267908]

theorem verifyUpper (hx : x ∈ Icc 0 (17/25)) :
    8964/1000*((1-x)^3) ≤ qUpper x*(1+2008/100*((1-x)^3)^2) := by
  have h : Wall.scan verifyUpperData 0 26 18 = true := by decide +kernel
  have hh := Wall.scan_ok h (by decide) (by decide) (z := x) (by norm_num; exact ⟨hx.1,hx.2.trans (by norm_num)⟩)
  rw [Int.cast_zero] at hh
  have he : Wall.val verifyUpperData x = 250000 * ((qUpper x*(1+2008/100*((1-x)^3)^2)) - (8964/1000*((1-x)^3))) := by
    norm_num [verifyUpperData,Wall.val,qUpper]
    ring
  linarith only [he,hh]

theorem intUpper (z : ℝ) :
    IntervalIntegrable (gain qUpper) volume 0 z ∧
    (∫ y in (0:ℝ)..z, gain qUpper y) = primUpper (coord z) := by
  apply int_gain (by unfold qUpper; fun_prop) _ (by norm_num [primUpper])
  intro x
  unfold primUpper qUpper
  convert (((((((hasDerivAt_const x (0:ℝ)).add ((hasDerivAt_pow 1 x).const_mul (12846/10000:ℝ))).add ((hasDerivAt_pow 2 x).const_mul (49935/20000:ℝ))).add ((hasDerivAt_pow 3 x).const_mul (-222243/30000:ℝ))).add ((hasDerivAt_pow 4 x).const_mul (1780335/40000:ℝ))).add ((hasDerivAt_pow 5 x).const_mul (-4393062/50000:ℝ))).add ((hasDerivAt_pow 6 x).const_mul (3061362/60000:ℝ))) using 1
  norm_num
  ring

theorem valUpperR : (∫ y in (0:ℝ)..roof, gain qUpper y) ≤ 15/10 := by
  rw [(intUpper _).2,primUpper]
  have h := rangeR
  linarith only [h.2,
    pow_le_pow_left₀ (show 0 ≤ coord roof from (by norm_num : (0:ℝ) ≤ 67804/100000).trans h.1) h.2 2,
    pow_le_pow_left₀ (by norm_num) h.1 3,
    pow_le_pow_left₀ (show 0 ≤ coord roof from (by norm_num : (0:ℝ) ≤ 67804/100000).trans h.1) h.2 4,
    pow_le_pow_left₀ (by norm_num) h.1 5,
    pow_le_pow_left₀ (show 0 ≤ coord roof from (by norm_num : (0:ℝ) ≤ 67804/100000).trans h.1) h.2 6]

end
end VortexM2.Six
