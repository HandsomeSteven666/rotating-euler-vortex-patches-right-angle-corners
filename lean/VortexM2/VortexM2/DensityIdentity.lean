import VortexM2.DensitySeries

open Set MeasureTheory Filter
namespace VortexM2.Density
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly val mul add sum_val mul_val)
variable {G P : ℝ → ℝ} {Y M : ℝ} {c : List ℚ} {A H : Poly}

theorem base_pos (A : Poly) : (0:ℝ) < base A := by
  unfold base scale
  positivity

theorem den_pos (A : Poly) : (0:ℝ) < den A := by
  rw [den,Int.cast_mul]
  have h := base_pos A
  positivity

theorem bottom_val (A : Poly) (z : ℝ) :
    val (bottom A) (coord z) = (den A:ℝ)*mellinQ (centerPolynomial (decode A)) z := by
  rw [bottom,sum_val,mul_val,sum_val,val,val,val,coeff_val,mellinQ,coord,den,Int.cast_mul]
  push_cast
  ring

def short (H : Poly) (z : ℝ) := val H (coord z) / (unit:ℝ)

theorem error_val (A H : Poly) (z : ℝ) (P : ℝ → ℝ) (hP : P = centerPolynomial (decode A)) :
    val (error A H) (coord z) =
      (den A:ℝ)^2 * (unit:ℝ) * ((1+(mellinQ P z)^2) * short H z - (P z)^2) := by
  have hu : (unit:ℝ) ≠ 0 := by norm_num [unit]
  subst P
  unfold error
  rw [sum_val,prod_val,sum_val,val,val,prod_val,bottom_val,mul_val,prod_val,coeff_val,short,den]
  push_cast
  field_simp
  ring

end
end VortexM2.Density
