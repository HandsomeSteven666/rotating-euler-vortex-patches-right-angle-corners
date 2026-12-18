import VortexM2.CrownRegion

open Set MeasureTheory Filter
namespace VortexM2.Crown
noncomputable section
open BoundaryLog (pad)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u : ℂ}

open Canopy (Range factor decay den coord lift one real_log response)

theorem factor_gap (hz : 60 ≤ Z.re) (x : ℝ) : ‖factor x Z-factor 1 Z‖ ≤ |x-1|/100000 := by
  rw [factor,factor,sub_sub_sub_cancel_left,norm_sub_rev,← sub_mul,← Complex.ofReal_sub,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (decay_le hz) (abs_nonneg _)

theorem den_gap (hx : Range x) (hz : 60 ≤ Z.re) :
    x*‖den x Z-den 1 Z‖ ≤ 97*|x-1| := by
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

variable (ht : Disk.audit A = true)
include ht

theorem q_gap (hx : Range x) (hz : 60 ≤ Z.re) :
    x*‖Disk.q A (coord x Z)-Disk.q A (coord 1 Z)‖ ≤ 2*|x-1|/25 := by
  have hi := q_diff ht (disk hx hz) (disk one hz)
  have he := hi.trans (mul_le_mul_of_nonneg_left (delta_coord hx one hz) two_pos.le)
  exact (mul_le_mul_of_nonneg_left he hx.1.le).trans
    (by linarith only [den_gap hx hz,abs_nonneg (x-1)])

theorem q_size (hx : Range x) (hz : 60 ≤ Z.re) : ‖Disk.q A (coord x Z)‖ ≤ 2 := by
  have he := norm_sub_le_norm_sub_add_norm_sub (Disk.q A (coord x Z)) 1 0
  rw [sub_zero,sub_zero,norm_one] at he
  linarith only [he,q_error ht (disk hx hz)]

theorem almost (hx : Range x) (hz : 60 ≤ Z.re) : ‖response A x Z-1‖ ≤ 1/20 := by
  rw [response,show factor x Z*Disk.q A (coord x Z)-1 =
      (factor x Z-1)*Disk.q A (coord x Z)+(Disk.q A (coord x Z)-1) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  exact (add_le_add (mul_le_mul (close hx hz) (q_size ht hx hz) (norm_nonneg _)
    (by norm_num)) (q_error ht (disk hx hz))).trans (by norm_num)

theorem response_gap (hx : Range x) (hz : 60 ≤ Z.re) :
    x*‖response A x Z-response A 1 Z‖ ≤ |x-1|/5 := by
  have hf : ‖factor 1 Z‖ ≤ 2 := by
    have he := norm_sub_le_norm_sub_add_norm_sub (factor 1 Z) 1 0
    rw [sub_zero,sub_zero,norm_one] at he
    linarith only [he,close one hz]
  rw [response,response,show factor x Z*Disk.q A (coord x Z)-factor 1 Z*Disk.q A (coord 1 Z) =
    (factor x Z-factor 1 Z)*Disk.q A (coord x Z) +
      factor 1 Z*(Disk.q A (coord x Z)-Disk.q A (coord 1 Z)) by ring]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hx.1.le).trans ?_
  rw [norm_mul,norm_mul,mul_add]
  have he := mul_le_mul (factor_gap hz x) (q_size ht hx hz) (norm_nonneg _) (by positivity)
  refine (add_le_add (mul_le_mul hx.2 he (by positivity) (by norm_num))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf (norm_nonneg _)) hx.1.le)).trans ?_
  linarith only [q_gap ht hx hz,abs_nonneg (x-1)]

theorem level (hx : Range x) (hz : 60 ≤ Z.re) : ‖lift A x Z-x‖ ≤ x/20 := by
  rw [lift,← mul_sub_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1]
  exact (mul_le_mul_of_nonneg_left (almost ht hx hz) hx.1.le).trans_eq (by ring)

theorem drift (hx : Range x) (hz : 60 ≤ Z.re) :
    ‖lift A x Z-lift A 1 Z-((x-1:ℝ):ℂ)‖ ≤ |x-1|/4 := by
  rw [lift,lift,show (x:ℂ)*response A x Z-(↑(1:ℝ):ℂ)*response A 1 Z-((x-1:ℝ):ℂ) =
    (x:ℂ)*(response A x Z-response A 1 Z) + ((x-1:ℝ):ℂ)*(response A 1 Z-1) by push_cast;ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hx.1]
  exact (add_le_add (response_gap ht hx hz)
    (mul_le_mul_of_nonneg_left (almost ht one hz) (abs_nonneg _))).trans_eq (by ring)


omit ht
open Canopy (Good axis axis_size from_im)
variable (hx : Range x) (hz : 60 ≤ Z.re)
include ht hx hz

theorem lift_size : ‖lift A x Z‖ ≤ 128 := by
  have he := norm_sub_le_norm_sub_add_norm_sub (lift A x Z) (x:ℂ) 0
  rw [sub_zero,sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1] at he
  linarith only [he,level ht hx hz,hx.2]

theorem base_log (hp : pad 1 ≤ x) : Good (-lift A x Z-axis x) := by
  apply from_im (hp.trans (le_abs_self x))
  · have he := (Complex.abs_im_le_norm _).trans (level ht hx hz)
    rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at he
    rw [Complex.neg_im,abs_neg,abs_of_pos hx.1]
    linarith only [he,hx.1]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg,axis_size,abs_of_pos hx.1]
  linarith only [lift_size ht hx hz,hx.2]

theorem side_log (hp : pad 1 ≤ |p|) (ha : |x-1| ≤ |p|) (hb : |p| ≤ 97) :
    Good (-lift A x Z-(axis p-lift A 1 Z)) := by
  rw [show -lift A x Z-(axis p-lift A 1 Z) = -(lift A x Z-lift A 1 Z)-axis p by ring]
  apply from_im hp
  · have he := (Complex.abs_im_le_norm _).trans (drift ht hx hz)
    rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at he
    rw [Complex.neg_im,abs_neg]
    exact he.trans (by linarith only [ha])
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg,axis_size]
  linarith only [norm_sub_le (lift A x Z) (lift A 1 Z),lift_size ht hx hz,lift_size ht one hz,hb]


omit ht hx hz
open Canopy (leaf total Site flat_holo)
open Tangent (flat slope)
theorem leaf_bound (ht : Disk.audit A = true) (hx : Site x) (hz : 60 ≤ Z.re)
    (ha : |x-1| ≤ |p|) (hb : |p| ≤ 97) :
    AnalyticAt ℂ (leaf A x p) Z ∧ ‖leaf A x p Z‖ ≤ 2^21 := by
  have hl := side_log ht hx.range hz (hx.diff.trans ha) ha hb
  have hr := base_log ht hx.range hz hx.start
  have h1 : AnalyticAt ℂ (fun W => -lift A x W) Z := (analytic hx.range hz A).neg
  have h2 : AnalyticAt ℂ (fun W => axis p-lift A 1 W) Z :=
    analyticAt_const.sub (analytic one hz A)
  have h3 : AnalyticAt ℂ (fun _ : ℂ => axis x) Z := analyticAt_const
  constructor
  · exact flat_holo h1 h2 h3 hl hr
  have hw : ‖axis x-(axis p-lift A 1 Z)‖ ≤ 512 := by
    refine (norm_sub_le _ _).trans ((add_le_add le_rfl (norm_sub_le _ _)).trans ?_)
    rw [axis_size,axis_size,abs_of_pos hx.range.1]
    linarith only [hx.range.2,hb,lift_size ht one hz]
  have hv : ‖slope (-lift A x Z) (axis p-lift A 1 Z) (axis x)‖ ≤ 1040 :=
    (norm_sub_le _ _).trans ((add_le_add hl.log_size hr.log_size).trans (by norm_num))
  rw [leaf,flat]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_ofNat,norm_mul,Complex.norm_ofNat]
  have he := hl.2
  calc
    _ ≤ (2:ℝ)*512*1040 + 2*512 := by gcongr
    _ ≤ _ := by norm_num

theorem total_bound (ht : Disk.audit A = true) (hx : Site x) (hz : 60 ≤ Z.re) :
    AnalyticAt ℂ (total A x) Z ∧ ‖total A x Z‖ ≤ 2^22 := by
  have hp : |x-1| ≤ |x+1| := by
    rw [abs_of_pos (add_pos hx.range.1 zero_lt_one),abs_le]
    constructor <;> linarith only [hx.range.1]
  have hu : |x+1| ≤ 97 := by
    rw [abs_of_pos (add_pos hx.range.1 zero_lt_one)]
    linarith only [hx.range.2]
  have h1 := leaf_bound ht hx hz hp hu
  have h2 := leaf_bound ht hx hz le_rfl (hp.trans hu)
  exact ⟨h1.1.add h2.1,(norm_add_le _ _).trans ((add_le_add h1.2 h2.2).trans (by norm_num))⟩

end
end VortexM2.Crown
