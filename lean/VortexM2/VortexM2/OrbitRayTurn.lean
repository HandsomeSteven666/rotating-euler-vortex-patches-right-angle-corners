import VortexM2.OrbitRay

open Set MeasureTheory Filter
namespace VortexM2.Orbit
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m k n j : ℕ}

namespace Ray
variable (h : Ray s a b r x y t)
include h

theorem turn_num : |(1-r)*b-(1-t)*y| ≤ 32*noise s := by
  have ha : |1-r| ≤ 1 := unit_abs ⟨sub_nonneg.mpr h.rad.2,sub_le_self _ h.rad.1⟩
  have hb : |1-r-(1-t)| ≤ noise s := by
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact h.drad
  exact (product ha h.sin hb h.dsin).trans (by linarith only [nn s])

theorem turn_den : |(1-a)*(1+r)-(1-x)*(1+t)| ≤ 32*noise s := by
  have hh : |1+t| ≤ 2 := (abs_add_le _ _).trans
    ((add_le_add le_rfl (unit_abs h.arg)).trans (by norm_num))
  have hu : |1-a-(1-x)| ≤ noise s := by
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact h.dcos
  have hv : |1+r-(1+t)| ≤ noise s := by
    rw [add_sub_add_left_eq_sub]
    exact h.drad
  exact (product (angle_abs h.ca) hh hu hv).trans (by linarith only [nn s])

theorem turn_cost : s*|turn a b r - turn x y t| ≤ 524288*eps := by
  have hu := range h.site
  exact (mul_le_mul_of_nonneg_left (atan_lip _ _) hu.1.le).trans
    (quot_cost hu h.sep_turn h.small_turn h.turn_num h.turn_den)

theorem sine_cost :
    s*|4*a*b*turn a b r-4*x*y*turn x y t| ≤ 2110000*eps := by
  have hp := (range h.site).1
  have hu := h.site.2.trans Real.pi_lt_four.le
  have hb : |a*b| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h.ca).trans h.sb
  have he : |a*b-x*y| ≤ 2*noise s := (product h.ca h.sin h.dcos h.dsin).trans_eq (by ring)
  have hs := product (y:=turn a b r) hb (show |turn x y t| ≤ 2 from atan_bound _) he
    (le_refl |turn a b r-turn x y t|)
  rw [show 4*a*b*turn a b r-4*x*y*turn x y t =
    4*(a*b*turn a b r-x*y*turn x y t) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  have hx := mul_le_mul_of_nonneg_left hs hp.le
  have hn := mul_le_mul_of_nonneg_left (small (range h.site)) hp.le
  linarith only [hx,hn,h.turn_cost,mul_le_mul_of_nonneg_right hu ep.le,ep]

end Ray

end
end VortexM2.Orbit
