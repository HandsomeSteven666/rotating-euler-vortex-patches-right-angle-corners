import VortexM2.AxisReflect
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

open Set MeasureTheory Filter
namespace VortexM2.Axis
noncomputable section
open Sector
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

def main (w : ℂ) := 2*w.re + (w^2).re

theorem log_error {w : ℂ} (h : ‖w‖ ≤ 3/5) :
    |angleLog w-main w| ≤ 5/3*‖w‖^3 := by
  have hw : ‖-w‖ < 1 := by rw [norm_neg]; linarith
  have hi := (Complex.abs_re_le_norm _).trans (Complex.norm_log_sub_logTaylor_le 2 hw)
  have ht : Complex.logTaylor 3 (-w) = -w-w^2/2 := by
    norm_num [Complex.logTaylor,Finset.sum_range_succ]
    ring
  rw [ht,Complex.sub_re,Complex.log_re,← sub_eq_add_neg,Complex.sub_re,Complex.neg_re,
    Complex.div_ofNat_re,norm_neg] at hi
  have hq : (1-‖w‖)⁻¹ ≤ 5/2 := by
    rw [← one_div,div_le_iff₀ (by linarith : 0 < 1-‖w‖)]
    linarith only [h]
  norm_num at hi
  rw [angleLog,main,abs_le]
  constructor <;> linarith only [(abs_le.mp hi).1,(abs_le.mp hi).2,
    mul_le_mul_of_nonneg_left hq (pow_nonneg (norm_nonneg w) 3)]

theorem neg_step (d t : ℝ) : step (-d) t = star (step d t) := by
  apply Complex.ext <;> simp only [step,expPolar,polarUnit,Complex.star_def,
    Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Real.cos_neg,Real.sin_neg] <;> ring

theorem main_pair (w B : ℂ) :
    main (w*B) + main (star w*B) = 4*w.re*B.re+2*(w^2).re*(B^2).re := by
  simp only [main,mul_pow,Complex.star_def,← map_pow,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem pair_bound {w B : ℂ} (h : ‖w‖*‖B‖ ≤ 3/5) :
    |angleLog (w*B) + angleLog (star w*B) - (4*w.re*B.re+2*(w^2).re*(B^2).re)| ≤
      10/3*(‖w‖*‖B‖)^3 := by
  rw [← main_pair,add_sub_add_comm]
  have ha := log_error (w:=w*B) (by rwa [norm_mul])
  have hb := log_error (w:=star w*B) (by rwa [norm_mul,norm_star])
  refine (abs_add_le _ _).trans ((add_le_add ha hb).trans_eq ?_)
  rw [norm_mul,norm_mul,norm_star]
  ring

end
end VortexM2.Axis
