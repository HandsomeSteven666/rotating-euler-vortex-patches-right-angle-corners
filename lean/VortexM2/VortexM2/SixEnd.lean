import VortexM2.SixMoment

open Set MeasureTheory Filter
namespace VortexM2.Six
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

def qEnd (x : ℝ) := (698/10000) + (3963/10000)*x^1 + (-12546/10000)*x^2 + (44903/10000)*x^3
def primEnd (x : ℝ) := (0) + (2094/10000)*x^1 + (11889/20000)*x^2 + (-37638/30000)*x^3 + (134709/40000)*x^4

def verifyEndData : Wall.Poly := [26804,1602138,-25003584,149245511,-472179006,878810634,-995069010,675247248,-252921708,40277991]

theorem verifyEnd (hx : x ∈ Icc 0 (17/25)) :
    60*((1-x)^3) ≤ qEnd x*(1+897*((1-x)^3)^2) := by
  have h : Wall.scan verifyEndData 0 43 30 = true := by decide +kernel
  have hh := Wall.scan_ok h (by decide) (by decide) (z := x) (by norm_num; exact ⟨hx.1,hx.2.trans (by norm_num)⟩)
  rw [Int.cast_zero] at hh
  have he : Wall.val verifyEndData x = 10000 * ((qEnd x*(1+897*((1-x)^3)^2)) - (60*((1-x)^3))) := by
    norm_num [verifyEndData,Wall.val,qEnd]
    ring
  linarith only [he,hh]

theorem intEnd (z : ℝ) :
    IntervalIntegrable (gain qEnd) volume 0 z ∧
    (∫ y in (0:ℝ)..z, gain qEnd y) = primEnd (coord z) := by
  apply int_gain (by unfold qEnd; fun_prop) _ (by norm_num [primEnd])
  intro x
  unfold primEnd qEnd
  convert (((((hasDerivAt_const x (0:ℝ)).add ((hasDerivAt_pow 1 x).const_mul (2094/10000:ℝ))).add ((hasDerivAt_pow 2 x).const_mul (11889/20000:ℝ))).add ((hasDerivAt_pow 3 x).const_mul (-37638/30000:ℝ))).add ((hasDerivAt_pow 4 x).const_mul (134709/40000:ℝ))) using 1
  norm_num
  ring

theorem valEndR : (∫ y in (0:ℝ)..roof, gain qEnd y) ≤ 74/100 := by
  rw [(intEnd _).2,primEnd]
  have h := rangeR
  linarith only [h.2,
    pow_le_pow_left₀ (show 0 ≤ coord roof from (by norm_num : (0:ℝ) ≤ 67804/100000).trans h.1) h.2 2,
    pow_le_pow_left₀ (by norm_num) h.1 3,
    pow_le_pow_left₀ (show 0 ≤ coord roof from (by norm_num : (0:ℝ) ≤ 67804/100000).trans h.1) h.2 4]

end
end VortexM2.Six
