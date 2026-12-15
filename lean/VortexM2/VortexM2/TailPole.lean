import VortexM2.LimitPole
import VortexM2.PivotHeight

open Set MeasureTheory Filter
namespace VortexM2.Tail
noncomputable section
open Sector Axis
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}

theorem pole_sq (hn : 0 < kernelN s y) :
    2*(pole s y ^ 2).re = kernelU s y - kernelUy s y := by
  have he : 2*‖pole s y‖^2 = Real.exp y / kernelN s y := by
    rw [pole,norm_inv,inv_pow,step_sq,Real.exp_neg]
    field_simp
    ring
  have hq : kernelU s y - kernelUy s y = (kernelU s y)^2 - Real.exp y / kernelN s y := by
    have hu : kernelUy s y = Real.cosh y / kernelN s y - (Real.sinh y / kernelN s y)^2 := by
      rw [kernelUy,div_pow,show Real.cosh y / kernelN s y =
        Real.cosh y * kernelN s y / (kernelN s y)^2 by
          rw [sq,mul_div_mul_right _ _ hn.ne'],← sub_div]
      congr 1
      rw [kernelN]
      linarith only [Real.cosh_sq_sub_sinh_sq y]
    rw [hu,kernelU,← Real.cosh_add_sinh,add_div]
    ring
  rw [hq,← he,← pole_re hn,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    pow_two (pole s y),Complex.mul_re]
  ring

theorem step_size (hd : 0 < d) (ht : t ∈ Icc 0 (5*d)) : ‖step d t‖ ≤ 6*d := by
  have hv := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
  have ha : 0 ≤ 1-Real.exp (-t) := sub_nonneg.mpr hv
  have he : 1-Real.exp (-t) ≤ 5*d := by linarith only [Real.add_one_le_exp (-t),ht.2]
  have hb : ‖step d t‖^2 = (1-Real.exp (-t))^2+2*Real.exp (-t)*(1-Real.cos d) := by
    rw [step_sq,kernelN,Real.cosh_eq,Real.exp_neg]
    field_simp
    ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [hb]
  linarith only [pow_le_pow_left₀ ha he 2,sq_nonneg d,
    (mul_le_of_le_one_left (sub_nonneg.mpr (Real.cos_le_one d)) hv).trans (one_sub_cos_le_quad d)]

def sqPart (d t : ℝ) := (Pivot.re d t)^2 - (Pivot.im d t)^2

theorem square (hd : 0 < d) (t : ℝ) : (step d t ^ 2).re = d^2*sqPart d t := by
  rw [sqPart,mul_sub,← mul_pow,← mul_pow,Pivot.re_eq hd,Pivot.im_eq hd,pow_two (step d t),
    Complex.mul_re]
  simp only [step,expPolar,Complex.sub_re,Complex.one_re,Complex.mul_re,
    Complex.sub_im,Complex.one_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    polarUnit,Pivot.decay]
  ring

theorem gap (hm : m = 2 ∨ m = 3) (hd : 0 < d) (t : ℝ) :
    (step d t).re = height m t + d^2*Pivot.gap m d t := by
  rw [← Pivot.gap_eq hm hd,Pivot.re_eq hd,comp_re,correctionH,Pivot.decay]
  ring

end
end VortexM2.Tail
