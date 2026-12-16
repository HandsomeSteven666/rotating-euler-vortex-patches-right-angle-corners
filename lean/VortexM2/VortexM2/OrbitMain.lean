import VortexM2.OrbitRayLog

open Set MeasureTheory Filter
namespace VortexM2.Orbit
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m k n j : ℕ}

theorem weight_le (hx : |x| ≤ 1) : |2*x^2-1| ≤ 1 := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs,one_pow] at hh
  rw [abs_le]
  constructor <;> linarith only [sq_nonneg x,hh]

namespace Ray
variable (h : Ray s a b r x y t)
include h

theorem difference :
    |(2*a^2-1)*delta a r - (2*x^2-1)*delta x t| ≤ 50176*eps := by
  have hh : |2*a^2-1-(2*x^2-1)| ≤ 4*noise s := by
    rw [sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [square h.ca h.cos h.dcos]
  rw [mul_comm (2*a^2-1),mul_comm (2*x^2-1)]
  exact (product h.delta_bound (weight_le h.cos) h.delta_cost hh).trans
    (by linarith only [small (range h.site)])

theorem main_cost : s*|main a b r - main x y t| ≤ 2400000*eps := by
  have hp := (range h.site).1
  rw [main,main,add_sub_add_comm]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hp.le).trans ?_
  rw [mul_add]
  exact (add_le_add (mul_le_mul (h.site.2.trans Real.pi_lt_four.le) h.difference
    (abs_nonneg _) (by norm_num)) h.sine_cost).trans (by linarith only [ep])

theorem main_bound : |main a b r| ≤ 280 := by
  have he : |4*a*b| ≤ 4 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    exact (mul_le_of_le_one_right (by positivity) h.sb).trans
      (mul_le_of_le_one_right (by norm_num) h.ca)
  rw [main]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul (weight_le h.ca) h.delta_bound (abs_nonneg _) zero_le_one)
    (mul_le_mul he (show |turn a b r| ≤ 2 from atan_bound _) (abs_nonneg _)
      (by norm_num))).trans (by norm_num)

end Ray

end
end VortexM2.Orbit
