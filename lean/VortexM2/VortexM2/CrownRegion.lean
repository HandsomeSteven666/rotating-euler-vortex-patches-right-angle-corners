import VortexM2.CanopyField

open Set MeasureTheory Filter
namespace VortexM2.Crown
noncomputable section
open BoundaryLog (log_twice)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u : ℂ}

open Canopy (Range decay factor den coord lift)
/-- A larger region for the inverse logarithmic coordinate. The polynomial
bounds depend on the second constraint alone. -/
def Region (Z : ℂ) := ‖Z‖ ≤ 1/52 ∧ ‖88*Z-1‖ ≤ 2

theorem decay_le (hz : 60 ≤ Z.re) : ‖decay Z‖ ≤ 1/100000 := by
  rw [decay,norm_div,Complex.norm_ofNat,Complex.norm_exp,Complex.sub_re,Complex.one_re]
  have hv := Real.exp_le_exp.mpr (show 1-Z.re ≤ -(20*1) by linarith only [hz])
  rw [Real.exp_neg,show (20:ℝ)*1 = (20:ℕ)*1 by norm_num,Real.exp_nat_mul] at hv
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by linarith only [Real.exp_one_gt_d9] : 2 ≤ Real.exp 1) 20
  have hu : (Real.exp 1 ^ 20)⁻¹ ≤ ((2:ℝ)^20)⁻¹ := by
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hh
  exact (div_le_div_of_nonneg_right (hv.trans hu) (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)

theorem close (hx : Range x) (hz : 60 ≤ Z.re) : ‖factor x Z-1‖ ≤ 1/1000 := by
  rw [factor,sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hx.1]
  exact (mul_le_mul hx.2 (decay_le hz) (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem side (hx : Range x) (hz : 60 ≤ Z.re) : 1/2 ≤ (factor x Z).re := by
  have he := abs_le.mp ((Complex.abs_re_le_norm _).trans (close hx hz))
  rw [Complex.sub_re,Complex.one_re] at he
  linarith only [he.1]

theorem high (hx : Range x) (hz : 60 ≤ Z.re) : 52 ≤ (den x Z).re := by
  have ha : Real.log (2*x) ≤ 6 := by
    have ht := Real.log_le_log (mul_pos two_pos hx.1)
      (show 2*x ≤ (2:ℝ)^8 by linarith only [hx.2])
    rw [Real.log_pow] at ht
    norm_num only [Nat.cast_ofNat] at ht
    linarith only [ht,Real.log_two_lt_d9]
  have hl := log_twice ((close hx hz).trans (by norm_num))
  rw [add_sub_cancel] at hl
  have he := (Complex.re_le_norm _).trans hl
  rw [den,Complex.sub_re,Complex.sub_re,Complex.ofReal_re]
  linarith only [ha,hz,he,close hx hz]

theorem den_low (hx : Range x) (hz : 60 ≤ Z.re) : 52 ≤ ‖den x Z‖ :=
  (high hx hz).trans (Complex.re_le_norm _)

theorem den_ne (hx : Range x) (hz : 60 ≤ Z.re) : den x Z ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (den_low hx hz))

theorem disk (hx : Range x) (hz : 60 ≤ Z.re) : Region (coord x Z) := by
  have hp := den_low hx hz
  have he := high hx hz
  have hu : ‖88-den x Z‖ ≤ ‖den x Z‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    norm_num
    linarith only [he]
  rw [Region,coord]
  have ht : 0 < ‖den x Z‖ := by linarith only [hp]
  constructor
  · rw [norm_inv,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hp
  rw [show 88*(den x Z)⁻¹-1 = (88-den x Z)/den x Z by
    rw [sub_div,div_self (den_ne hx hz),div_eq_mul_inv],norm_div]
  exact ((div_le_one ht).mpr hu).trans (by norm_num)

theorem analytic (ha : Range x) (hz : 60 ≤ Z.re) (A : Wall.Poly) :
    AnalyticAt ℂ (lift A x) Z := by
  have hh : AnalyticAt ℂ decay Z :=
    (analyticAt_const.sub analyticAt_id).cexp.div analyticAt_const (by norm_num)
  have hf : AnalyticAt ℂ (factor x) Z := analyticAt_const.sub (analyticAt_const.mul hh)
  have hl : factor x Z ∈ Complex.slitPlane := Or.inl (by linarith only [side ha hz])
  have hd : AnalyticAt ℂ (den x) Z :=
    (analyticAt_id.sub analyticAt_const).sub ((analyticAt_clog hl).comp hf)
  have hc : AnalyticAt ℂ (coord x) Z := hd.inv (den_ne ha hz)
  exact analyticAt_const.mul (hf.mul ((Disk.q_holo A _).comp hc))

theorem delta_coord (ha : Range x) (hb : Range y) (hz : 60 ≤ Z.re) :
    ‖coord x Z-coord y Z‖ ≤ ‖den x Z-den y Z‖/2704 := by
  have hx := den_ne ha hz
  have hy := den_ne hb hz
  rw [coord,coord,show (den x Z)⁻¹-(den y Z)⁻¹ = (den y Z-den x Z)/(den x Z*den y Z) by
    field_simp,norm_div,norm_sub_rev,norm_mul]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num)
    (le_trans (by norm_num) (mul_le_mul (den_low ha hz) (den_low hb hz)
      (by norm_num) (norm_nonneg _)))


open Disk (poly q value_le value_diff norm_base audited)
open Density (coeff base base_pos)
open Disk (weight slope)
theorem poly_le (ht : Disk.audit A = true) (hz : Region Z) : ‖poly A Z‖ ≤ 3/2 := by
  have hg : 2*(weight (coeff A):ℝ) ≤ 3*(base A:ℝ) := by exact_mod_cast (audited ht).1
  rw [poly,norm_div,norm_base,div_le_iff₀ (base_pos A)]
  exact (value_le _ hz.2).trans (by linarith only [hg])

theorem poly_diff (ht : Disk.audit A = true) (hx : Region X) (hz : Region Z) :
    ‖poly A X - poly A Z‖ ≤ 4*‖X-Z‖ := by
  have hg : 22*(slope (coeff A):ℝ) ≤ (base A:ℝ) := by exact_mod_cast (audited ht).2
  rw [poly,poly,← sub_div,norm_div,norm_base,div_le_iff₀ (base_pos A)]
  refine (value_diff _ hx.2 hz.2).trans ?_
  rw [sub_sub_sub_cancel_right,← mul_sub,norm_mul,Complex.norm_ofNat]
  linarith only [mul_le_mul_of_nonneg_right hg (norm_nonneg (X-Z))]

theorem q_error (ht : Disk.audit A = true) (hz : Region Z) : ‖q A Z - 1‖ ≤ 3/100 := by
  rw [q,sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul]
  exact (mul_le_mul hz.1 (poly_le ht hz) (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem q_diff (ht : Disk.audit A = true) (hx : Region X) (hz : Region Z) :
    ‖q A X - q A Z‖ ≤ 2*‖X-Z‖ := by
  rw [q,q,show (1:ℂ)-X*poly A X-(1-Z*poly A Z) =
    -((X-Z)*poly A X+Z*(poly A X - poly A Z)) by ring,norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (poly_le ht hx) (norm_nonneg _))
    (mul_le_mul hz.1 (poly_diff ht hx hz) (norm_nonneg _) (by norm_num))).trans ?_
  linarith only [norm_nonneg (X-Z)]

end
end VortexM2.Crown
