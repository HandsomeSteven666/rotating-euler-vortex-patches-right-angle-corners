import VortexM2.SixMoment

open Set MeasureTheory Filter
namespace VortexM2.Six
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

def qSquare (x : ℝ) := (1507/10000) + (22975/10000)*x^1 + (-187628/10000)*x^2 + (1399540/10000)*x^3 + (-3287050/10000)*x^4 + (2291590/10000)*x^5
def primSquare (x : ℝ) := (0) + (4521/10000)*x^1 + (68925/20000)*x^2 + (-562884/30000)*x^3 + (4198620/40000)*x^4 + (-9861150/50000)*x^5 + (6874770/60000)*x^6

def verifySquareData : Wall.Poly := [13188453,-737599051,17141086526,-208536184146,1547260759813,-7686966914731,27124329642232,-70619728579632,139012341588897,-209924405240271,244835523875058,-220450056547686,152012215613871,-78868093052601,29819057280408,-7760590921080,1243790438130,-92582527590]

theorem verifySquare (hx : x ∈ Icc 0 (17/25)) :
    qSquare x*((1+201/10*((1-x)^3)^2)^2) ≤ (896/100*((1-x)^3))^2 := by
  have h : Wall.scan verifySquareData 0 72 49 = true := by decide +kernel
  have hh := Wall.scan_ok h (by decide) (by decide) (z := x) (by norm_num; exact ⟨hx.1,hx.2.trans (by norm_num)⟩)
  rw [Int.cast_zero] at hh
  have he : Wall.val verifySquareData x = 1000000 * (((896/100*((1-x)^3))^2) - (qSquare x*((1+201/10*((1-x)^3)^2)^2))) := by
    norm_num [verifySquareData,Wall.val,qSquare]
    ring
  linarith only [he,hh]

theorem intSquare (z : ℝ) :
    IntervalIntegrable (gain qSquare) volume 0 z ∧
    (∫ y in (0:ℝ)..z, gain qSquare y) = primSquare (coord z) := by
  apply int_gain (by unfold qSquare; fun_prop) _ (by norm_num [primSquare])
  intro x
  unfold primSquare qSquare
  convert (((((((hasDerivAt_const x (0:ℝ)).add ((hasDerivAt_pow 1 x).const_mul (4521/10000:ℝ))).add ((hasDerivAt_pow 2 x).const_mul (68925/20000:ℝ))).add ((hasDerivAt_pow 3 x).const_mul (-562884/30000:ℝ))).add ((hasDerivAt_pow 4 x).const_mul (4198620/40000:ℝ))).add ((hasDerivAt_pow 5 x).const_mul (-9861150/50000:ℝ))).add ((hasDerivAt_pow 6 x).const_mul (6874770/60000:ℝ))) using 1
  norm_num
  ring

theorem valSquareT : 64/100 ≤ (∫ y in (0:ℝ)..level, gain qSquare y) := by
  rw [(intSquare _).2,primSquare]
  have h := rangeT
  linarith only [h.1,
    pow_le_pow_left₀ (by norm_num) h.1 2,
    pow_le_pow_left₀ (show 0 ≤ coord level from (by norm_num : (0:ℝ) ≤ 39346/100000).trans h.1) h.2 3,
    pow_le_pow_left₀ (by norm_num) h.1 4,
    pow_le_pow_left₀ (show 0 ≤ coord level from (by norm_num : (0:ℝ) ≤ 39346/100000).trans h.1) h.2 5,
    pow_le_pow_left₀ (by norm_num) h.1 6]

theorem valSquareP : 104/100 ≤ (∫ y in (0:ℝ)..seam, gain qSquare y) := by
  rw [(intSquare _).2,primSquare]
  have h := rangeP
  linarith only [h.1,
    pow_le_pow_left₀ (by norm_num) h.1 2,
    pow_le_pow_left₀ (show 0 ≤ coord seam from (by norm_num : (0:ℝ) ≤ 60015/100000).trans h.1) h.2 3,
    pow_le_pow_left₀ (by norm_num) h.1 4,
    pow_le_pow_left₀ (show 0 ≤ coord seam from (by norm_num : (0:ℝ) ≤ 60015/100000).trans h.1) h.2 5,
    pow_le_pow_left₀ (by norm_num) h.1 6]

end
end VortexM2.Six
