import VortexM2.AxisPole
import VortexM2.TipSize
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open Set MeasureTheory Filter
namespace VortexM2.Axis
noncomputable section
open Sector
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

structure Target (d t : ℝ) : Prop where
  arg : d ∈ Ioc 0 (1/1000000)
  ht : t ∈ Icc (99/100*d) (107/100*d)

theorem Target.pos (h : Target d t) : 0 ≤ t := by linarith only [h.arg.1,h.ht.1]
theorem Target.incl (h : Target d t) : d ∈ Icc 0 Real.pi :=
  ⟨h.arg.1.le,by linarith only [h.arg.2,Real.pi_gt_three]⟩

theorem exp_range (h : Target d t) : Real.exp (-t) ∈ Icc (9999/10000) 1 :=
  ⟨by linarith only [Real.add_one_le_exp (-t),h.ht.2,h.arg.2],
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr h.pos)⟩

theorem comp_re (d t : ℝ) :
    (step d t).re = correctionH t + Real.exp (-t)*(1-Real.cos d) := by
  simp only [step,correctionH,expPolar,Complex.sub_re,Complex.one_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,polarUnit]
  ring

theorem turn (h : Target d t) :
    Real.exp (-t)*(1-Real.cos d) ∈ Icc (49/100*d^2) (d^2/2) := by
  have hd : d ∈ Ioc 0 (1/100) := ⟨h.arg.1,by linarith [h.arg.2]⟩
  have hh := mul_le_mul (exp_range h).1 (Tip.cos_small hd) (by positivity) (Real.exp_pos _).le
  exact ⟨by linarith only [hh,sq_nonneg d],
    (mul_le_of_le_one_left (sub_nonneg.mpr (Real.cos_le_one d)) (exp_range h).2).trans
      (one_sub_cos_le_quad d)⟩

theorem real_range (h : Target d t) :
    (step d t).re ∈ Icc (989/1000*d) (1071/1000*d) := by
  rw [comp_re]
  have he : d^2 ≤ d/1000000 := by
    linarith only [mul_le_mul_of_nonneg_right h.arg.2 h.arg.1.le]
  have ht := pow_le_pow_left₀ h.pos h.ht.2 2
  constructor
  · linarith only [h.ht.1,ht,he,h.arg.1,(turn h).1,height_minus_correction_le_quad h.pos]
  linarith only [h.ht.2,h.arg.1,correctionH_le_height t,(turn h).2,he]

theorem imag_range (h : Target d t) :
    -(step d t).im ∈ Icc (999/1000*d) d := by
  have hd := h.arg.1
  have hs : 9999/10000*d ≤ Real.sin d := by
    linarith only [sin_cubic_lower hd.le,hd,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le h.arg.2 2) hd.le]
  have hh := mul_le_mul (exp_range h).1 hs (by positivity) (Real.exp_pos _).le
  simp only [step,expPolar,Complex.sub_im,Complex.one_im,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,polarUnit,zero_mul,add_zero,zero_sub,neg_neg]
  exact ⟨by linarith only [hh,hd],(mul_le_of_le_one_left
    ((show 0 ≤ 9999/10000*d by positivity).trans hs) (exp_range h).2).trans (Real.sin_le hd.le)⟩

theorem correction_le (hm : 2 ≤ m) (t : ℝ) : correctionH t ≤ height m t := by
  have ht : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hb : 0 < 2/(m:ℝ) := div_pos two_pos (by linarith)
  have he : 2/(m:ℝ) ≤ 1 := (div_le_one (by linarith : (0:ℝ)<m)).mpr ht
  have hc := convexOn_exp.2 (mem_univ (-t)) (mem_univ (0:ℝ)) hb.le (sub_nonneg.mpr he) (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one,mul_neg] at hc
  rw [correctionH,height,weight,neg_mul,le_div_iff₀ hb]
  linarith only [hc]

theorem real_shift (hm : 2 ≤ m) (h : Target d t) :
    |(step d t).re - height m t| ≤ d^2/2 := by
  rw [comp_re,abs_le]
  constructor
  · linarith only [(turn h).1,(height_gap hm h.pos).1,pow_le_pow_left₀ h.pos h.ht.2 2,
      height_minus_correction_le_quad h.pos,sq_nonneg d]
  linarith only [(turn h).2,correction_le hm t]

end
end VortexM2.Axis
