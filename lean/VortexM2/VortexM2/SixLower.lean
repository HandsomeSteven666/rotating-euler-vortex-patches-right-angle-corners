import VortexM2.SixMoment

open Set MeasureTheory Filter
namespace VortexM2.Six
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

def qLower (x : ℝ) := (4216/10000) + (8045/10000)*x^1 + (60175/10000)*x^2 + (-119484/10000)*x^3
def primLower (x : ℝ) := (0) + (12648/10000)*x^1 + (24135/20000)*x^2 + (180525/30000)*x^3 + (-358452/40000)*x^4

def verifyLowerData : Wall.Poly := [6424,699001,-13017895,89578819,-305895669,582976581,-652898451,431198265,-156192879,24016284]

theorem verifyLower (hx : x ∈ Icc 0 (17/25)) :
    qLower x*(1+201/10*((1-x)^3)^2) ≤ 896/100*((1-x)^3) := by
  have h : Wall.scan verifyLowerData 0 50 34 = true := by decide +kernel
  have hh := Wall.scan_ok h (by decide) (by decide) (z := x) (by norm_num; exact ⟨hx.1,hx.2.trans (by norm_num)⟩)
  rw [Int.cast_zero] at hh
  have he : Wall.val verifyLowerData x = 100000 * ((896/100*((1-x)^3)) - (qLower x*(1+201/10*((1-x)^3)^2))) := by
    norm_num [verifyLowerData,Wall.val,qLower]
    ring
  linarith only [he,hh]

theorem intLower (z : ℝ) :
    IntervalIntegrable (gain qLower) volume 0 z ∧
    (∫ y in (0:ℝ)..z, gain qLower y) = primLower (coord z) := by
  apply int_gain (by unfold qLower; fun_prop) _ (by norm_num [primLower])
  intro x
  unfold primLower qLower
  convert (((((hasDerivAt_const x (0:ℝ)).add ((hasDerivAt_pow 1 x).const_mul (12648/10000:ℝ))).add ((hasDerivAt_pow 2 x).const_mul (24135/20000:ℝ))).add ((hasDerivAt_pow 3 x).const_mul (180525/30000:ℝ))).add ((hasDerivAt_pow 4 x).const_mul (-358452/40000:ℝ))) using 1
  norm_num
  ring

theorem valLowerT : 80/100 ≤ (∫ y in (0:ℝ)..level, gain qLower y) := by
  rw [(intLower _).2,primLower]
  have h := rangeT
  linarith only [h.1,
    pow_le_pow_left₀ (by norm_num) h.1 2,
    pow_le_pow_left₀ (by norm_num) h.1 3,
    pow_le_pow_left₀ (show 0 ≤ coord level from (by norm_num : (0:ℝ) ≤ 39346/100000).trans h.1) h.2 4]

theorem valLowerP : 11/10 ≤ (∫ y in (0:ℝ)..seam, gain qLower y) := by
  rw [(intLower _).2,primLower]
  have h := rangeP
  linarith only [h.1,
    pow_le_pow_left₀ (by norm_num) h.1 2,
    pow_le_pow_left₀ (by norm_num) h.1 3,
    pow_le_pow_left₀ (show 0 ≤ coord seam from (by norm_num : (0:ℝ) ≤ 60015/100000).trans h.1) h.2 4]

end
end VortexM2.Six
