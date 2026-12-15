import VortexM2.RidgeNodes
import VortexM2.RidgeOrigin
import Mathlib.Analysis.SpecialFunctions.Integrals

open Set MeasureTheory
namespace VortexM2.Ridge
noncomputable section
variable {d s y t x z a b : ℝ} {F : ℝ → ℝ} {m i j : ℕ}
local notation "P" => (prec:ℝ)
local notation "U" => (unit:ℝ)
local notation "L" => (base:ℝ)
variable {D S : Box} {c k : ℝ}

theorem first_int : IntervalIntegrable first volume 0 (node 3) :=
  (intervalIntegral.intervalIntegrable_log'.const_mul (4:ℝ)).sub
    (continuous_const.intervalIntegrable _ _)

theorem first_bound : tick * (-(64*27)) ≤ ∫ s in (0:ℝ)..node 3, first s := by
  have hp : (1:ℝ)/2^15 ≤ node 3 := by
    norm_num [node,tick]
    linarith only [Real.pi_gt_three]
  have h := Real.log_le_log (by norm_num) hp
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_pow,Real.log_one] at h
  have h1 : Real.log 16 = 4*Real.log 2 := by
    rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]
    norm_num
  have hb : -64 ≤ 4*Real.log (node 3)-4-2*Real.log 16 := by
    push_cast at h
    linarith only [h,h1,Real.log_two_lt_d9]
  have hi : IntervalIntegrable (fun _ : ℝ => 2*Real.log 16) volume 0 (node 3) :=
    continuous_const.intervalIntegrable _ _
  unfold first
  rw [intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_log'.const_mul (4:ℝ)) hi,
    intervalIntegral.integral_const_mul,integral_log,intervalIntegral.integral_const,smul_eq_mul]
  have hx : node 3 = tick*27 := by norm_num [node]
  linarith only [mul_le_mul_of_nonneg_left hb (node_pos (by decide : 0 < 3)).le,hx]

end
end VortexM2.Ridge
