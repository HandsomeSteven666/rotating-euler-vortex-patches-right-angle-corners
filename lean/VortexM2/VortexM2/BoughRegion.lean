import VortexM2.BoughProfile
import VortexM2.CanopyReal

open Set MeasureTheory Filter
namespace VortexM2.Bough
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Canopy (Range factor decay den)
open BoundaryLog (log_twice)

def response (A : Wall.Poly) (x : ℝ) (Z : ℂ) := factor x Z*q A (Canopy.coord x Z)
def lift (A : Wall.Poly) (x : ℝ) (Z : ℂ) := x*response A x Z

theorem exp_small (hz : 14 ≤ Z.re) : ‖Complex.exp (1-Z)‖ ≤ 1/400000 := by
  rw [Complex.norm_exp,Complex.sub_re,Complex.one_re,show 1-Z.re = -(Z.re-1) by ring,
    Real.exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  refine le_trans ?_ (Real.exp_le_exp.mpr (show (13:ℕ)*1 ≤ Z.re-1 by norm_num;linarith only [hz]))
  rw [Real.exp_nat_mul]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10)
    (by linarith only [Real.exp_one_gt_d9] : 27/10 ≤ Real.exp 1) 13)

theorem decay_le (hz : 14 ≤ Z.re) : ‖decay Z‖ ≤ 1/100000 := by
  rw [decay,norm_div,Complex.norm_ofNat]
  linarith only [exp_small hz]

theorem close (hx : Range x) (hz : 14 ≤ Z.re) : ‖factor x Z-1‖ ≤ 1/1000 := by
  rw [factor,sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hx.1]
  exact (mul_le_mul hx.2 (decay_le hz) (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem side (hx : Range x) (hz : 14 ≤ Z.re) : 1/2 ≤ (factor x Z).re := by
  have he := abs_le.mp ((Complex.abs_re_le_norm _).trans (close hx hz))
  rw [Complex.sub_re,Complex.one_re] at he
  linarith only [he.1]


theorem lower (hx : Range x) (hz : 14 ≤ Z.re) :
    14-Real.log (2*x)-1/100 ≤ (den x Z).re := by
  have hl := log_twice ((close hx hz).trans (by norm_num))
  rw [add_sub_cancel] at hl
  have he := (Complex.re_le_norm _).trans hl
  rw [den,Complex.sub_re,Complex.sub_re,Complex.ofReal_re]
  linarith only [hz,he,close hx hz]

theorem high (hx : Range x) (hz : 14 ≤ Z.re) : 8 ≤ (den x Z).re := by
  have ht := Real.log_le_log (mul_pos two_pos hx.1)
      (show 2*x ≤ (2:ℝ)^8 by linarith only [hx.2])
  rw [Real.log_pow] at ht
  norm_num only [Nat.cast_ofNat] at ht
  linarith only [ht,Real.log_two_lt_d9,lower hx hz]

theorem start (hz : 14 ≤ Z.re) : 13 ≤ ‖den 1 Z‖ := by
  have h := (lower Canopy.one hz).trans (Complex.re_le_norm _)
  rw [mul_one] at h
  linarith only [h,Real.log_two_lt_d9]

theorem den_low (hx : Range x) (hz : 14 ≤ Z.re) : 8 ≤ ‖den x Z‖ :=
  (high hx hz).trans (Complex.re_le_norm _)

theorem den_ne (hx : Range x) (hz : 14 ≤ Z.re) : den x Z ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (den_low hx hz))

theorem disk (hx : Range x) (hz : 14 ≤ Z.re) : region (Canopy.coord x Z) := by
  have hp := den_low hx hz
  have he := high hx hz
  have hu : ‖16-den x Z‖ ≤ ‖den x Z‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    norm_num
    linarith only [he]
  rw [region,Canopy.coord]
  have ht : 0 < ‖den x Z‖ := by linarith only [hp]
  constructor
  · rw [norm_inv,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hp
  rw [show 16*(den x Z)⁻¹-1 = (16-den x Z)/den x Z by
    rw [sub_div,div_self (den_ne hx hz),div_eq_mul_inv],norm_div]
  exact ((div_le_one ht).mpr hu).trans (by norm_num)

theorem analytic (ha : Range x) (hz : 14 ≤ Z.re) (A : Wall.Poly) :
    AnalyticAt ℂ (lift A x) Z := by
  have hh : AnalyticAt ℂ decay Z :=
    (analyticAt_const.sub analyticAt_id).cexp.div analyticAt_const (by norm_num)
  have hf : AnalyticAt ℂ (factor x) Z := analyticAt_const.sub (analyticAt_const.mul hh)
  have hl : factor x Z ∈ Complex.slitPlane := Or.inl (by linarith only [side ha hz])
  have hd : AnalyticAt ℂ (den x) Z :=
    (analyticAt_id.sub analyticAt_const).sub ((analyticAt_clog hl).comp hf)
  have hc : AnalyticAt ℂ (Canopy.coord x) Z := hd.inv (den_ne ha hz)
  exact analyticAt_const.mul (hf.mul ((q_holo A _).comp hc))

end
end VortexM2.Bough
