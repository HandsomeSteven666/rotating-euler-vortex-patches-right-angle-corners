import VortexM2.AlderSurface

open Set hiding prod
namespace VortexM2.Alder
noncomputable section
open Sector
open Wall (Poly add mul)
open Density (mass prod)
open Mask (pack)
open Frond (delay bump Circle)
open Cedar (Grid Block row load Exact shape sheet select)
open Sap (terms)
open scoped ComplexConjugate
variable {w k n m i j a b r s u v D E : ℕ} {p q : Poly}
variable {x y t a₀ b₀ h l ε δ : ℝ} {v₀ : Grid} {Z W X Y : ℂ}

def project (h l x y : ℝ) := (l*y-h*x)/(h+l)

def drift (v : Grid) (h l x y : ℝ) := l*dx 0 v x y+h*dy 0 v x y

theorem project_range (hh : 0 < h) (hl : 0 < l) (hx : x ∈ Icc (-1:ℝ) 1)
    (hy : y ∈ Icc (-1:ℝ) 1) : project h l x y ∈ Icc (-1:ℝ) 1 := by
  rw [project]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hy.1 hl.le,mul_le_mul_of_nonneg_left hx.2 hh.le]
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hy.2 hl.le,mul_le_mul_of_nonneg_left hx.1 hh.le]

theorem along (hx : x ∈ Icc (-1:ℝ) 1) (hy : x+y ∈ Icc (-1:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : x+t*y ∈ Icc (-1:ℝ) 1 := by
  rcases le_total 0 y with h₁|h₁
  · constructor <;> linarith only [hx.1,hy.2,mul_nonneg ht.1 h₁,
      mul_le_mul_of_nonneg_right ht.2 h₁]
  constructor <;> linarith only [hx.2,hy.1,mul_nonpos_of_nonneg_of_nonpos ht.1 h₁,
    mul_le_mul_of_nonpos_right ht.2 h₁]

theorem transport (hh : 0 < h) (hl : 0 < l) (hx : x ∈ Icc (-1:ℝ) 1)
    (hy : y ∈ Icc (-1:ℝ) 1)
    (hc : ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (-1:ℝ) 1, |drift v₀ h l x y| ≤ ε) :
    let z := project h l x y
    |value 0 v₀ x y-value 0 v₀ (-z) z| ≤ 2/(h+l)*ε := by
  let z := project h l x y
  let c := (x+y)/(h+l)
  have hp : 0 < h+l := by positivity
  have hz := project_range hh hl hx hy
  have ha : -z+l*c=x := by unfold c z project;field_simp;ring
  have hb : z+h*c=y := by unfold c z project;field_simp;ring
  let X := fun t : ℝ => -z+t*(l*c)
  let Y := fun t : ℝ => z+t*(h*c)
  have hv : |c| ≤ 2/(h+l) := by
    unfold c
    rw [abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right (by rw [abs_le]; constructor <;>
      linarith only [hx.1,hx.2,hy.1,hy.2]) hp.le
  have hd (t : ℝ) : HasDerivAt (fun t => value 0 v₀ (X t) (Y t))
      (c*drift v₀ h l (X t) (Y t)) t := by
    have hX : HasDerivAt X (l*c) t := by
      simpa only [one_mul] using (((hasDerivAt_id' t).mul_const (l*c)).const_add (-z))
    have hY : HasDerivAt Y (h*c) t := by
      simpa only [one_mul] using (((hasDerivAt_id' t).mul_const (h*c)).const_add z)
    convert path hX hY 0 v₀ using 1
    rw [drift]
    ring
  have hu (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖c*drift v₀ h l (X t) (Y t)‖ ≤ 2/(h+l)*ε := by
    have hn : -z ∈ Icc (-1:ℝ) 1 := by
      constructor <;> linarith only [hz.1,hz.2]
    have hX : X t ∈ Icc (-1:ℝ) 1 := along hn (by rwa [ha]) ht
    have hY : Y t ∈ Icc (-1:ℝ) 1 := along hz (by rwa [hb]) ht
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul hv (hc _ hX _ hY) (abs_nonneg _) (by positivity)
  have he := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) hu (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  simpa only [Real.norm_eq_abs,X,Y,one_mul,zero_mul,ha,hb,add_zero,sub_zero,abs_one,mul_one]
    using he

end
end VortexM2.Alder
