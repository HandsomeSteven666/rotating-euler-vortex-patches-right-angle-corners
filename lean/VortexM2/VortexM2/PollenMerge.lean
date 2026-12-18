import VortexM2.PollenPoint

open Filter Set
namespace VortexM2.Pollen
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Bud (angle approx)
open BoundaryLog (unitStep width target)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

variable {g : ℝ}

def power (z : ℂ) (n : ℕ) : ℝ := (z^(n+2)).re
def incoming (z : ℂ) (g : ℝ) (n : ℕ) :=
  4608*(2*power z n+g*power z (n+1))/(n+1:ℝ)

def center (z : ℂ) (g : ℝ) (n : ℕ) :=
  incoming z g n-9216*power z n/(n+2:ℝ)

def weight (z : ℂ) (g : ℝ) (n : ℕ) :=
  9216/((n+1:ℝ)*(n+2:ℝ))*power z n+
    9216*g/((n+1:ℝ)*(n+3:ℝ))*power z (n+1)

theorem merge (z : ℂ) (g : ℝ) (n : ℕ) :
    center z g n - 4608*g*power z (n+1)/(n+3:ℝ) = weight z g n := by
  unfold weight center incoming
  field_simp
  ring

theorem monomial (z : ℂ) (n : ℕ) :
    Grove.coeff (-z) n = -(z^(n+2))/((n:ℂ)+2) := by
  rw [Grove.coeff,pow_succ,neg_pow]
  push_cast
  have hh : (-1:ℂ)^(n+2)*(-1)^(n+2) = 1 := by rw [← mul_pow];norm_num
  congr 1
  linear_combination -z^(n+2)*hh

theorem monomial_re (z : ℂ) (n : ℕ) :
    (Grove.coeff (-z) n).re = -power z n/(n+2:ℝ) := by
  rw [monomial,show (n:ℂ)+2 = ((n+2:ℝ):ℂ) by push_cast;rfl,Complex.div_ofReal_re,
    Complex.neg_re,power]

theorem first_term (h : u = 1+(g:ℂ)*z) :
    4608*((-z)^2*(1+u)).re = incoming z g 0 := by
  rw [h,show (-z)^2*(1+(1+(g:ℂ)*z)) = (↑(2:ℝ):ℂ)*z^2+(g:ℂ)*z^3 by push_cast;ring,
    Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  norm_num [incoming,power]

theorem next_term (h : u = 1+(g:ℂ)*z) (n : ℕ) :
    4608*(Grove.coeff (-z) n*(-z)*(1+u)).re = incoming z g (n+1) := by
  have he : Grove.coeff (-z) n*(-z)*(1+u) =
      ((↑(2:ℝ):ℂ)*z^(n+1+2)+(g:ℂ)*z^(n+1+1+2))/((n+2:ℝ):ℂ) := by
    rw [h,monomial,div_mul_eq_mul_div,div_mul_eq_mul_div]
    push_cast
    rw [show n+1+2 = n+2+1 by omega,show n+1+1+2 = n+2+1+1 by omega,
      pow_succ z (n+2+1),pow_succ z (n+2)]
    ring
  rw [he,Complex.div_ofReal_re,Complex.add_re,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul,incoming,power,power,Nat.cast_succ]
  rw [show (n:ℝ)+1+1 = n+2 by ring]
  ring

end
end VortexM2.Pollen
