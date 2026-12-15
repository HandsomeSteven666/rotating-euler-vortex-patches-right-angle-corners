import VortexM2.SixMoment

open Set MeasureTheory Filter
namespace VortexM2.Six
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

def qMass (x : ℝ) := (-262/10000) + (10154/10000)*x^1 + (-14862/10000)*x^2 + (1377/10000)*x^3
def primMass (x : ℝ) := (0) + (-786/10000)*x^1 + (30462/20000)*x^2 + (-44586/30000)*x^3 + (4131/40000)*x^4

def verifyMassData : Wall.Poly := [2096,-39484,303300,-1174282,2668692,-3980346,4211731,-3268425,1859184,-746479,193484,-27255,1377]

theorem verifyMass (hx : x ∈ Icc 0 (17/25)) :
    qMass x*((1+((1-x)^3))^3) ≤ 1706/1000*((1-x)^3)*(1-((1-x)^3)) := by
  have h : Wall.scan verifyMassData 0 24 17 = true := by decide +kernel
  have hh := Wall.scan_ok h (by decide) (by decide) (z := x) (by norm_num; exact ⟨hx.1,hx.2.trans (by norm_num)⟩)
  rw [Int.cast_zero] at hh
  have he : Wall.val verifyMassData x = 10000 * ((1706/1000*((1-x)^3)*(1-((1-x)^3))) - (qMass x*((1+((1-x)^3))^3))) := by
    norm_num [verifyMassData,Wall.val,qMass]
    ring
  linarith only [he,hh]

theorem intMass (z : ℝ) :
    IntervalIntegrable (gain qMass) volume 0 z ∧
    (∫ y in (0:ℝ)..z, gain qMass y) = primMass (coord z) := by
  apply int_gain (by unfold qMass; fun_prop) _ (by norm_num [primMass])
  intro x
  unfold primMass qMass
  convert (((((hasDerivAt_const x (0:ℝ)).add ((hasDerivAt_pow 1 x).const_mul (-786/10000:ℝ))).add ((hasDerivAt_pow 2 x).const_mul (30462/20000:ℝ))).add ((hasDerivAt_pow 3 x).const_mul (-44586/30000:ℝ))).add ((hasDerivAt_pow 4 x).const_mul (4131/40000:ℝ))) using 1
  norm_num
  ring

theorem valMassT : 11/100 ≤ (∫ y in (0:ℝ)..level, gain qMass y) := by
  rw [(intMass _).2,primMass]
  have h := rangeT
  linarith only [h.2,
    pow_le_pow_left₀ (by norm_num) h.1 2,
    pow_le_pow_left₀ (show 0 ≤ coord level from (by norm_num : (0:ℝ) ≤ 39346/100000).trans h.1) h.2 3,
    pow_le_pow_left₀ (by norm_num) h.1 4]

theorem valMassP : 19/100 ≤ (∫ y in (0:ℝ)..seam, gain qMass y) := by
  rw [(intMass _).2,primMass]
  have h := rangeP
  linarith only [h.2,
    pow_le_pow_left₀ (by norm_num) h.1 2,
    pow_le_pow_left₀ (show 0 ≤ coord seam from (by norm_num : (0:ℝ) ≤ 60015/100000).trans h.1) h.2 3,
    pow_le_pow_left₀ (by norm_num) h.1 4]

end
end VortexM2.Six
