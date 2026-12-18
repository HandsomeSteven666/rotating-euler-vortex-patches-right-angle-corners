import VortexM2.BoughRegion
import VortexM2.GradedWindows

open Set MeasureTheory Filter
namespace VortexM2.Bough
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Canopy (Range den one factor)

theorem real_log (hx : Range x) : x*|Real.log x| ≤ 6*|x-1| := by
  have hp := hx.1
  rcases le_total x 1 with he|he
  · rw [abs_of_nonpos (Real.log_nonpos hp.le he),abs_of_nonpos (sub_nonpos.mpr he)]
    have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at hh
    have hf := mul_le_mul_of_nonneg_left hh hp.le
    rw [mul_sub,mul_inv_cancel₀ hp.ne'] at hf
    linarith only [hf,he]
  rw [abs_of_nonneg (Real.log_nonneg he),abs_of_nonneg (sub_nonneg.mpr he)]
  rcases le_total x 6 with hl | hl
  · exact mul_le_mul hl (Real.log_le_sub_one_of_pos hp) (Real.log_nonneg he) (by norm_num)
  have ht := (Real.log_le_log hp hx.2).trans Graded.ninety_six.2
  linarith only [hl,mul_le_mul_of_nonneg_left ht hp.le]

theorem delta_coord (hx : Range x) (hz : 14 ≤ Z.re) :
    ‖Canopy.coord x Z-Canopy.coord 1 Z‖ ≤ ‖den x Z-den 1 Z‖/104 := by
  have ha := den_ne hx hz
  have hb := den_ne one hz
  rw [Canopy.coord,Canopy.coord,
    show (den x Z)⁻¹-(den 1 Z)⁻¹ = (den 1 Z-den x Z)/(den x Z*den 1 Z) by field_simp,
    norm_div,norm_sub_rev,norm_mul]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num)
    (le_trans (by norm_num) (mul_le_mul (den_low hx hz) (start hz)
      (by norm_num) (norm_nonneg _)))

theorem factor_gap (hz : 14 ≤ Z.re) (x : ℝ) : ‖factor x Z-factor 1 Z‖ ≤ |x-1|/100000 := by
  rw [factor,factor,sub_sub_sub_cancel_left,norm_sub_rev,← sub_mul,← Complex.ofReal_sub,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (decay_le hz) (abs_nonneg _)

theorem den_gap (hx : Range x) (hz : 14 ≤ Z.re) :
    x*‖den x Z-den 1 Z‖ ≤ 7*|x-1| := by
  have hp := hx.1
  have he := VortexM2.Lens.log_diff (side hx hz) (side one hz)
  have hh : x*‖Complex.log (factor x Z)-Complex.log (factor 1 Z)‖ ≤ |x-1| := by
    have hl := he.trans (mul_le_mul_of_nonneg_left (factor_gap hz x) two_pos.le)
    exact (mul_le_mul hx.2 hl (norm_nonneg _) (by norm_num)).trans
      (by linarith only [abs_nonneg (x-1)])
  rw [den,den,sub_sub_sub_comm,sub_sub_sub_cancel_left,norm_sub_rev,
    Real.log_mul (by norm_num) hp.ne',mul_one,← Complex.ofReal_sub,show Real.log (2:ℝ) -
      (Real.log 2 + Real.log x) = -Real.log x by ring]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hp.le).trans ?_
  rw [mul_add,Complex.norm_real,Real.norm_eq_abs,abs_neg]
  linarith only [real_log hx,hh]

variable (ht : audit A = true)
include ht

theorem q_gap (hx : Range x) (hz : 14 ≤ Z.re) :
    x*‖q A (Canopy.coord x Z)-q A (Canopy.coord 1 Z)‖ ≤ 23*|x-1|/100 := by
  have hi := q_diff ht (disk hx hz) (disk one hz)
  have he := hi.trans (mul_le_mul_of_nonneg_left (delta_coord hx hz) (by norm_num))
  exact (mul_le_mul_of_nonneg_left he hx.1.le).trans
    (by linarith only [den_gap hx hz,abs_nonneg (x-1)])

theorem q_size (hx : Range x) (hz : 14 ≤ Z.re) : ‖q A (Canopy.coord x Z)‖ ≤ 2 := by
  have he := norm_sub_le_norm_sub_add_norm_sub (q A (Canopy.coord x Z)) 1 0
  rw [sub_zero,sub_zero,norm_one] at he
  linarith only [he,q_error ht (disk hx hz)]

theorem almost (hx : Range x) (hz : 14 ≤ Z.re) : ‖response A x Z-1‖ ≤ 1/4 := by
  rw [response,show factor x Z*q A (Canopy.coord x Z)-1 =
      (factor x Z-1)*q A (Canopy.coord x Z)+(q A (Canopy.coord x Z)-1) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  exact (add_le_add (mul_le_mul (close hx hz) (q_size ht hx hz) (norm_nonneg _)
    (by norm_num)) (q_error ht (disk hx hz))).trans (by norm_num)

theorem response_gap (hx : Range x) (hz : 14 ≤ Z.re) :
    x*‖response A x Z-response A 1 Z‖ ≤ |x-1|/4 := by
  have hf : ‖factor 1 Z‖ ≤ 1001/1000 := by
    have he := norm_sub_le_norm_sub_add_norm_sub (factor 1 Z) 1 0
    rw [sub_zero,sub_zero,norm_one] at he
    linarith only [he,close one hz]
  rw [response,response,show factor x Z*q A (Canopy.coord x Z)-factor 1 Z*q A (Canopy.coord 1 Z) =
    (factor x Z-factor 1 Z)*q A (Canopy.coord x Z) +
      factor 1 Z*(q A (Canopy.coord x Z)-q A (Canopy.coord 1 Z)) by ring]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hx.1.le).trans ?_
  rw [norm_mul,norm_mul,mul_add]
  have he := mul_le_mul (factor_gap hz x) (q_size ht hx hz) (norm_nonneg _) (by positivity)
  refine (add_le_add (mul_le_mul hx.2 he (by positivity) (by norm_num))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf (norm_nonneg _)) hx.1.le)).trans ?_
  linarith only [q_gap ht hx hz,abs_nonneg (x-1)]

theorem level (hx : Range x) (hz : 14 ≤ Z.re) : ‖lift A x Z-x‖ ≤ x/4 := by
  rw [lift,← mul_sub_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1]
  exact (mul_le_mul_of_nonneg_left (almost ht hx hz) hx.1.le).trans_eq (by ring)

theorem drift (hx : Range x) (hz : 14 ≤ Z.re) :
    ‖lift A x Z-lift A 1 Z-((x-1:ℝ):ℂ)‖ ≤ |x-1|/2 := by
  rw [lift,lift,show (x:ℂ)*response A x Z-(↑(1:ℝ):ℂ)*response A 1 Z-((x-1:ℝ):ℂ) =
    (x:ℂ)*(response A x Z-response A 1 Z) + ((x-1:ℝ):ℂ)*(response A 1 Z-1) by push_cast;ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hx.1]
  exact (add_le_add (response_gap ht hx hz)
    (mul_le_mul_of_nonneg_left (almost ht one hz) (abs_nonneg _))).trans_eq (by ring)


theorem size (hx : Range x) (hz : 14 ≤ Z.re) : ‖lift A x Z‖ ≤ 5/4*x := by
  have he := norm_sub_le_norm_sub_add_norm_sub (lift A x Z) (x:ℂ) 0
  rw [sub_zero,sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1] at he
  linarith only [he,level ht hx hz]

end
end VortexM2.Bough
