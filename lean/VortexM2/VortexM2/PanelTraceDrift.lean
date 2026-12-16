import VortexM2.PanelTraceWindowPath

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

theorem Arc.anchor_distance (h : Arc a x d) :
    d ≤ |d-a| ∧ |d-a| * (1-x) = |centerPoint a x d-d| := by
  constructor
  · rcases h.endpoint with he|he
    · rw [he,sub_zero,abs_of_pos h.angle.1]
    rw [he]
    exact le_trans (by linarith only [h.angle.2] : d ≤ -(d-2*Real.pi)) (neg_le_abs _)
  rw [show centerPoint a x d-d = (d-a)*(-(1-x)) by unfold centerPoint;ring,
    abs_mul,abs_neg,abs_of_pos (sub_pos.mpr h.openUnit.2)]

theorem path_im_deriv (h : Velocity A (point a u Z)) :
    HasDerivAt (fun v : ℝ => (Atlas.graph A (point a v Z)).im)
      (deriv (Atlas.graph A) (point a u Z)*(Z-a)).im u := by
  have hv : HasDerivAt (fun V : ℂ => (Z-a)*V+a) (Z-a) (u:ℂ) := by
    exact (((hasDerivAt_const (u:ℂ) (Z-a)).mul (hasDerivAt_id _)).add
      (hasDerivAt_const _ (a:ℂ))).congr_deriv (by simp)
  have he := ((h.holo.differentiableAt.hasDerivAt.comp (u:ℂ) hv).mul_const (-Complex.I)).real_of_complex
  simpa only [Function.comp_apply,mul_neg,Complex.neg_re,Complex.mul_I_re,neg_neg,
    point] using he

theorem Arc.drift (h : Arc a x d) (hz : ‖Z-d‖ ≤ window d) (hv : Velocity A X) :
    |(deriv (Atlas.graph A) X*(Z-a)).im| ≤ 4/5*|d-a| := by
  have hh : ‖Z-d‖ ≤ |d-a|/16 := by
    linarith only [hz,(window_range h.angle).1,h.anchor_distance.1]
  have hr : |(Z-a).re| ≤ 17/16*|d-a| := by
    have he := norm_sub_le_norm_sub_add_norm_sub Z (d:ℂ) a
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at he
    exact (Complex.abs_re_le_norm _).trans (by linarith only [he,hh])
  have hi := (Complex.abs_im_le_norm _).trans hh
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at hi
  rw [Complex.mul_im,Complex.sub_im,Complex.ofReal_im,sub_zero]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul ((Complex.abs_re_le_norm _).trans hv.speed) hi (abs_nonneg _)
    (by norm_num)) (mul_le_mul hv.drift hr (abs_nonneg _) (by norm_num))).trans_eq (by ring)

end
end VortexM2.PanelTrace
