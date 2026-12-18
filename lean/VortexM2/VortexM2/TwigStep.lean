import VortexM2.TwigTail

open Set MeasureTheory Filter
namespace VortexM2.Twig
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open BoundaryLog
open Primitive (rad)
variable {g : ℝ}

theorem small (m : ℕ) (hd : 0 ≤ d) (ht : 0 ≤ t) (hb : t ≤ 2*d) :
    ‖1-mfoldPolarPoint m d t‖ ≤ 9/4*(d/m) := by
  let r := rad m t
  have hp : 0 ≤ d/m := div_nonneg hd (Nat.cast_nonneg _)
  have hr : r ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (div_nonneg ht (Nat.cast_nonneg _)))
  have hh : 1-r ≤ 2*(d/m) := by
    have hu := div_le_div_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) m)
    rw [mul_div_assoc] at hu
    unfold r rad
    linarith only [hu,Real.add_one_le_exp (-(t/m))]
  have hs := pow_le_pow_left₀ (sub_nonneg.mpr hr) hh 2
  have ha : 2*r*(1-Real.cos (d/m)) ≤ (d/m)^2 := by
    have hu := mul_le_of_le_one_left (sub_nonneg.mpr (Real.cos_le_one (d/m))) hr
    linarith only [hu,one_sub_cos_le_quad (d/m)]
  apply le_of_sq_le_sq _ (by positivity)
  change ‖(1:ℂ)-(r:ℂ)*polarUnit (d/m)‖^2 ≤ _
  rw [norm_sq_one_sub_polar]
  linarith only [hs,ha,sq_nonneg (d/m)]

theorem bound_unit (hm : 2 ≤ m) (hd : 0 < d) (ht : t ∈ Icc 0 (2*d)) :
    ‖unitStep (width m (96*d)) (mfoldPolarPoint m d t)‖ ≤ 1/base := by
  have hh := width_pos (le_trans (by decide : 1 ≤ 2) hm) (show 0 < 96*d by positivity)
  rw [unitStep,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,div_le_iff₀ hh]
  exact (small m hd.le ht.1 ht.2).trans_eq (by unfold width base;ring)

theorem coefficient (hw : ‖unitStep g u‖ ≤ 1/base) (i : ℕ) :
    ‖term g u (i+2)‖ * weight (i+1) ≤ 1/base := by
  have hp : 0 < (i:ℝ)+2 := by positivity
  have hn := base_pos
  rw [term,norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_pow,
    Complex.norm_natCast,weight]
  push_cast
  rw [show (i:ℝ)+1+1 = i+2 by ring,← mul_assoc,div_mul_cancel₀ _ hp.ne']
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw (i+2))
    (pow_nonneg hn.le _)).trans ?_
  rw [one_div,inv_pow,pow_succ base (i+1),mul_inv_rev,mul_assoc,inv_mul_cancel₀ (by positivity : base^(i+1) ≠ 0),mul_one]

theorem lower_coef (hw : ‖unitStep g u‖ ≤ 1/base) (i : ℕ) :
    ‖term g u (i+2)‖*weight i ≤ 1/base^2 := by
  have hp := base_pos
  have he : weight i*base ≤ weight (i+1) := by
    rw [weight,weight,mul_assoc,← pow_succ]
    exact mul_le_mul_of_nonneg_right (by push_cast;linarith) (by positivity)
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans
    ((coefficient hw i).trans_eq (by field_simp;ring))

end
end VortexM2.Twig
