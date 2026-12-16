import VortexM2.ReachTube

open Set MeasureTheory Filter
namespace VortexM2.Reach
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v w ρ R : ℝ} {U : ℂ}

variable {Z X Y : ℂ}
theorem Tube.arg_safe (h : Tube d s Z) (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hm : m ∈ Icc 2 3)
    (ha : 1/2^300 ≤ d/2^100) (hx : Away (room d s) (s+x)) (hy : t ∈ Icc 0 Real.pi) (k : ℕ) :
    argument A m k x t Z ∈ Complex.slitPlane ∧ ‖link A m k x t Z‖ ≤ 320 := by
  apply turn_safe hm ha
  · apply room_shift h.site hx
    simp only [Complex.add_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im]
    rw [show Z.re+x-(0-(Atlas.graph A Z).im)-(s+x) = Z.re-s+(Atlas.graph A Z).im by ring]
    have hi := Complex.abs_im_le_norm (Atlas.graph A Z - F s)
    have hr := Complex.abs_re_le_norm (Z-s)
    rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at hi
    rw [Complex.sub_re,Complex.ofReal_re] at hr
    exact (abs_add_le _ _).trans ((add_le_add hr hi).trans (h.shift ht hg))
  · simp only [Complex.add_im,Complex.ofReal_im,add_zero,Complex.sub_re,Complex.ofReal_re]
    have hb := abs_le.mp ((Complex.abs_re_le_norm _).trans (h.top ht hg))
    have hc := abs_le.mp h.depth
    constructor <;> linarith only [hb.1,hb.2,hc.1,hc.2,hy.1,hy.2,Real.pi_gt_three]

theorem link_holo (h : Tube d s Z) (ha : argument A m k x t Z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (link A m k x t) Z := by
  apply (analyticAt_clog ha).comp (f:=argument A m k x t)
  exact analyticAt_const.sub (turn_holo (analyticAt_id.add analyticAt_const)
    (analyticAt_const.sub (h.holo A)) m k)

theorem baseRadius_size (h : Tube d s Z) (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hm : 2 ≤ m) :
    ‖baseRadius A m Z‖ ≤ 9 := by
  have hp : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hb := abs_le.mp ((Complex.abs_re_le_norm _).trans (h.top ht hg))
  rw [baseRadius,Complex.norm_exp,Complex.neg_re,Complex.div_natCast_re]
  have he : -((Atlas.graph A Z).re/m) ≤ (2:ℝ) := by
    rw [neg_le,le_div_iff₀ (two_pos.trans_le hp)]
    linarith only [hp,hb.1]
  refine (Real.exp_le_exp.mpr he).trans ?_
  rw [show (2:ℝ) = (2:ℕ)*1 by norm_num,Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le Atlas.exp_one 2).trans (by norm_num)

theorem sheet_holo (h : Tube d s Z) (ha : argument A m k x t Z ∈ Complex.slitPlane)
    (hb : argument A m k 0 0 Z ∈ Complex.slitPlane) (U : ℂ) :
    AnalyticAt ℂ (sheet A m k U x t) Z := by
  have hr : AnalyticAt ℂ (baseRadius A m) Z := by
    unfold baseRadius
    simp only [div_eq_mul_inv]
    exact ((h.holo A).mul analyticAt_const).neg.cexp
  have hc : AnalyticAt ℂ (fun W => turn m k W 0) Z :=
    turn_holo analyticAt_id analyticAt_const _ _
  exact (((hr.pow 2).sub ((analyticAt_const.mul hc).pow 2)).mul
    ((link_holo h ha).sub (link_holo h hb))).sub
    ((analyticAt_const.mul hc).mul (hr.add hc))

end
end VortexM2.Reach
