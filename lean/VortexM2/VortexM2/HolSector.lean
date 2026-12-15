import VortexM2.DiskBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan

open Set MeasureTheory Filter
namespace VortexM2.Hol
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T : ℂ} {f g : ℂ → ℂ}

def wedge (X : ℂ) := 0 ≤ (X^2).re

theorem close (hx : ‖X-1‖ ≤ 1/25) : wedge X := by
  have hr := (Complex.abs_re_le_norm (X-1)).trans hx
  have hi := (Complex.abs_im_le_norm (X-1)).trans hx
  rw [Complex.sub_re,Complex.one_re,abs_le] at hr
  rw [Complex.sub_im,Complex.one_im,sub_zero] at hi
  have hm := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hm
  rw [wedge,pow_two,Complex.mul_re]
  nlinarith only [hr.1,hm]

theorem wedge.scale (hx : wedge X) (a : ℝ) : wedge ((a:ℂ)*X) := by
  rw [wedge,mul_pow,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_nonneg (sq_nonneg _) hx

theorem wedge.div (hx : wedge X) (a : ℝ) : wedge (X/(a:ℂ)) := by
  simpa only [Complex.ofReal_inv,div_eq_mul_inv,mul_comm] using hx.scale a⁻¹

theorem wedge.re_zero (hx : wedge X) (h : X.re = 0) : X = 0 := by
  rw [wedge,pow_two,Complex.mul_re,h] at hx
  exact Complex.ext h (by rw [Complex.zero_im]; nlinarith only [hx])

theorem wedge.positive (hx : wedge X) (ha : a ≠ 0) :
    0 < ((a:ℂ)^2+X^2).re := by
  rw [Complex.add_re,← Complex.ofReal_pow,Complex.ofReal_re]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) hx

theorem wedge.one (hx : wedge X) : 1 ≤ ‖1+X^2‖ := by
  refine le_trans ?_ (Complex.re_le_norm (1+X^2))
  rw [Complex.add_re,Complex.one_re]
  exact le_add_of_nonneg_right hx

end
end VortexM2.Hol
