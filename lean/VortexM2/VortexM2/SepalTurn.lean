import VortexM2.SepalGuard

open Filter Set
namespace VortexM2.Sepal
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Primitive (rad)
open Lens (root)
open BoundaryLog (width)

def exponent (x y : ℝ) : ℂ := -(x:ℂ)*((y:ℂ)+Complex.I)
def expo (x y : ℝ) := Complex.exp (exponent x y)
def defectAt (x y : ℝ) (W V : ℂ) := (expo x y-W)*V-((x/4:ℝ):ℂ)*W

theorem expo_eq (x y : ℝ) :
    expo x y = (Real.exp (-(x*y)):ℂ)*polarUnit (-x) := by
  rw [expo,Stem.polar_exp,Complex.ofReal_exp,← Complex.exp_add,exponent]
  congr 1
  push_cast
  ring

theorem expo_size (hx : 0 ≤ x) (hy : 0 ≤ y) : ‖expo x y‖ ≤ 1 := by
  rw [expo_eq,norm_mul,polarUnit_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hx hy))

theorem expo_change (hx : 0 < x) (hu : x ≤ 2) (hy : 0 ≤ y) (hh : |z₀-y| ≤ 1/2^82) :
    ‖expo x y-expo x z₀‖ ≤ x/2^81 := by
  have hd : ‖exponent x z₀-exponent x y‖ ≤ x/2^82 := by
    rw [exponent,exponent,← mul_sub,add_sub_add_right_eq_sub,norm_mul,norm_neg,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hh hx.le).trans_eq (by ring)
  have he := Tangent.one_term hd (by linarith only [hu])
  rw [norm_sub_rev,show expo x z₀-expo x y =
    expo x y*(Complex.exp (exponent x z₀-exponent x y)-1) by
      rw [mul_sub,mul_one,expo,expo,← Complex.exp_add,add_sub_cancel]]
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (expo_size hx.le hy)).trans
    (he.trans_eq (by ring))

theorem cancel (hs : 0 < s) (m j : ℕ) (t : ℝ) :
    ‖defectAt (s/m) (t/s) (root m j) V‖ =
      ‖((rad m t:ℂ)-polarUnit (Orbit.angle m j s))*V-
        (width m s:ℂ)*polarUnit (Orbit.angle m j s)‖ := by
  have he : s/m*(t/s) = t/m := by
    rw [div_mul_div_comm,mul_comm (m:ℝ),mul_div_mul_left _ _ hs.ne']
  have hw : width m s = s/m/4 := by unfold width;ring
  have hp : polarUnit (-(s/m))*polarUnit (s/m) = 1 := by
    rw [← polarUnit_add,neg_add_cancel]
    apply Complex.ext <;> simp [polarUnit]
  calc
    _ = ‖defectAt (s/m) (t/s) (root m j) V*polarUnit (s/m)‖ := by
      rw [norm_mul,polarUnit_norm,mul_one]
    _ = _ := by
      rw [defectAt,expo_eq,he,← show rad m t = Real.exp (-(t/m)) from rfl,
        hw,split_unit,sub_mul,mul_right_comm _ V,sub_mul,mul_assoc _ (polarUnit _) _,hp,mul_one,
        mul_assoc]

end
end VortexM2.Sepal
