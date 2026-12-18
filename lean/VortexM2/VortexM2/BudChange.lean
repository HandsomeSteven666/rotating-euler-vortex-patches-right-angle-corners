import VortexM2.BudRange

open Filter Set
namespace VortexM2.Bud
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Sepal (exponent expo defectAt scale)

theorem size_complex (hy : y ∈ Icc (0:ℝ) 2) : ‖(y:ℂ)+Complex.I‖ ≤ 3 := by
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy.1]
  linarith only [hy.2]

theorem exp_diff (hx : x ∈ Ioc (0:ℝ) 2) (hh : 0 < h) (hl : h ≤ x)
    (hg : x-h ≤ x/2^146) (hy : y ∈ Icc (0:ℝ) 2) (hp : |y-p| ≤ 1/2^80) :
    ‖expo h p-expo x y‖ ≤ x/2^78 := by
  have hd : ‖exponent h p-exponent x y‖ ≤ x/2^79 := by
    rw [show exponent h p-exponent x y =
        ((x-h:ℝ):ℂ)*((y:ℂ)+Complex.I)+(h:ℂ)*((y-p:ℝ):ℂ) by
          unfold exponent; push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hl),
      abs_of_pos hh]
    have h₁ := mul_le_mul_of_nonneg_left (size_complex hy) (sub_nonneg.mpr hl)
    have h₂ := mul_le_mul_of_nonneg_left hp hh.le
    linarith only [h₁,h₂,hl,hg,hh]
  have he := Tangent.one_term hd (by linarith only [hx.2])
  rw [show expo h p-expo x y = expo x y*(Complex.exp (exponent h p-exponent x y)-1) by
      rw [mul_sub,mul_one,expo,expo,← Complex.exp_add,add_sub_cancel],norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Sepal.expo_size hx.1.le hy.1)).trans
    (he.trans_eq (by ring))

theorem compare (hx : x ∈ Ioc (0:ℝ) 2) (hh : 0 < h) (hl : h ≤ x)
    (hg : x-h ≤ x/2^146) (hy : y ∈ Icc (0:ℝ) 2) (hp : |y-p| ≤ 1/2^80)
    (hw : ‖W‖ = 1) (hv : ‖V‖ ≤ 1)
    (hd : ‖defectAt x y W V‖ ≤ scale j x/2^75) :
    ‖defectAt h p W V‖ ≤ scale j h/2^73 := by
  have he := (mul_le_of_le_one_right (norm_nonneg _) hv).trans (exp_diff hx hh hl hg hy hp)
  refine (norm_le_norm_add_norm_sub' _ (defectAt x y W V)).trans
    ((add_le_add hd (le_refl _)).trans ?_)
  rw [defectAt,defectAt,sub_sub_sub_comm,← sub_mul,sub_sub_sub_cancel_right,← sub_mul]
  refine (add_le_add le_rfl (norm_sub_le (_ : ℂ) _)).trans ?_
  rw [norm_mul,norm_mul,hw,mul_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (by linarith only [hl] : h/4-x/4 ≤ 0)]
  unfold scale
  split <;> linarith only [he,hg,hx.2,hx.1]

end
end VortexM2.Bud
