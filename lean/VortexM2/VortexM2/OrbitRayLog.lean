import VortexM2.OrbitRayTurn

open Set MeasureTheory Filter
namespace VortexM2.Orbit
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m k n j : ℕ}

theorem free_log (hs : s ∈ Icc Tail.cut Real.pi) (hl : s^2/162 ≤ y) (hu : y ≤ 5) :
    |Real.log y| ≤ 136 := by
  have hd : (1:ℝ)/2^136 ≤ y := le_trans (by norm_num [Tail.cut] :
    (1:ℝ)/2^136 ≤ Tail.cut^2/162)
    ((div_le_div_of_nonneg_right (pow_le_pow_left₀ Bridge.pc.le hs.1 2) (by norm_num)).trans hl)
  have hq := Real.log_le_log (by positivity) hd
  rw [one_div,Real.log_inv,Real.log_pow] at hq
  push_cast at hq
  have hp := lt_of_lt_of_le (by positivity : (0:ℝ)<1/2^136) hd
  rw [abs_le]
  constructor <;> linarith only [hq,Real.log_two_lt_d9,hu,Real.log_le_sub_one_of_pos hp]

def delta (a r : ℝ) := Real.log (gap a r) - Real.log (2*(1-a))

namespace Ray
variable (h : Ray s a b r x y t)
include h

theorem short : s^2/162 ≤ 2*(1-a) :=
  h.sep.trans (le_mul_of_one_le_left ((div_nonneg (sq_nonneg _) (by norm_num)).trans h.sep)
    (by norm_num))

theorem delta_bound : |delta a r| ≤ 272 := by
  have hu : 1-a ≤ 2 := (le_abs_self _).trans (angle_abs h.ca)
  have hv : gap a r ≤ 5 := by
    have hh : (1-r)^2 ≤ 1 := pow_le_one₀ (sub_nonneg.mpr h.rad.2) (sub_le_self _ h.rad.1)
    unfold gap
    linarith only [hh,mul_le_mul_of_nonneg_left hu h.rad.1,h.rad.2]
  exact (abs_sub _ _).trans ((add_le_add (free_log h.site (gap_floor h.sep (range h.site)
    h.rad.1) hv) (free_log h.site h.short (by linarith only [hu]))).trans (by norm_num))

theorem delta_cost : |delta a r - delta x t| ≤ 32768*eps := by
  have he : |2*(1-a)-2*(1-x)| ≤ 32*noise s := by
    rw [← mul_sub,sub_sub_sub_cancel_left,abs_mul,abs_sub_comm x,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [h.dcos,nn s]
  have hs := range h.site
  have hh := gap_cost h.rad h.arg h.cos
    (h.drad.trans (by linarith only [nn s] : noise s ≤ 3*noise s)) h.dcos
  rw [delta,delta,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add
    (log_cost hs.1 (gap_floor h.sep hs h.rad.1) hh) (log_cost hs.1 h.short he)).trans_eq (by ring))

end Ray

end
end VortexM2.Orbit
