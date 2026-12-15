import VortexM2.SoloDensity

open Set MeasureTheory
namespace VortexM2.Gram
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ}

def num (s : ℝ) := s^2 + 4*s - 13/2
def line (s : ℝ) := 11/7 + (7/10)*s
def rise (s : ℝ) := s / (s+1/4)
def fall (s : ℝ) := line s / (s+1/4)

theorem pi : Real.pi ≤ 22/7 := by linarith only [Real.pi_lt_d4]

theorem tangent (hs : 0 < s) : Low.den s ≤ s * line s := by
  have h := Real.log_le_sub_one_of_pos (div_pos (half_pos Real.pi_pos) hs)
  have he : Real.log (Real.pi/s) = Real.log 2 + Real.log (Real.pi / 2 / s) := by
    rw [← Real.log_mul (by norm_num) (div_pos (half_pos Real.pi_pos) hs).ne']
    congr 1
    ring
  have hc : 1 + Real.log (Real.pi/s) ≤ 7/10 + Real.pi/2/s := by
    linarith only [h,he,Real.log_two_lt_d9]
  unfold Low.den endpointWeight
  refine (mul_le_mul_of_nonneg_left hc (sq_nonneg s)).trans ?_
  rw [mul_add,sq,mul_assoc s s (_ / s),mul_div_cancel₀ _ hs.ne']
  unfold line
  linarith only [mul_le_mul_of_nonneg_left pi hs.le]

theorem rise_mono (hs : 0 ≤ s) (ht : s ≤ t) : rise s ≤ rise t := by
  have := hs.trans ht
  rw [rise,rise,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [ht]

theorem fall_anti (hs : 0 ≤ s) (ht : s ≤ t) : fall t ≤ fall s := by
  have := hs.trans ht
  rw [fall,fall,div_le_div_iff₀ (by positivity) (by positivity)]
  unfold line
  linarith only [ht]

theorem num_mono (hs : 0 ≤ s) (ht : s ≤ t) : num s ≤ num t := by
  unfold num
  linarith only [ht,pow_le_pow_left₀ hs ht 2]

end
end VortexM2.Gram
