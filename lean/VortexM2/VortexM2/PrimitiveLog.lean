import VortexM2.FlatModel
import VortexM2.AnglePrimitive

open Set MeasureTheory Filter
namespace VortexM2.Primitive
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ}

def logAnti (a x : ℝ) := x*Real.log (a^2+x^2) - 2*x + 2*a*Real.arctan (x/a)

theorem log_deriv (h : 0 < a^2+x^2) :
    HasDerivAt (logAnti a) (Real.log (a^2+x^2)) x := by
  have hl := (((hasDerivAt_pow 2 x).const_add (a^2)).log h.ne')
  by_cases ha : a = 0
  · subst a
    have hx : x ≠ 0 := by rintro rfl;norm_num at h
    have he : logAnti 0 = fun y => y*Real.log ((0:ℝ)^2+y^2) - 2*y := by
      ext y
      simp [logAnti]
    rw [he]
    convert ((hasDerivAt_id' x).mul hl).sub ((hasDerivAt_id' x).const_mul 2) using 1
    simp only [Nat.cast_ofNat,pow_one,one_mul]
    field_simp
    ring
  have ht := (Real.hasDerivAt_arctan (x/a)).comp x ((hasDerivAt_id' x).div_const a)
  convert ((((hasDerivAt_id' x).mul hl).sub ((hasDerivAt_id' x).const_mul 2)).add
    (ht.const_mul (2*a))) using 1
  simp only [Nat.cast_ofNat,pow_one,one_mul]
  have hv : 0 < 1 + (x/a)^2 := by positivity
  field_simp
  ring

theorem log_integral (ha : a ≠ 0) (x y : ℝ) :
    (∫ v in x..y, Flat.logN a v) = logAnti a y - logAnti a x := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => log_deriv (Flat.norm_pos ha v)) ((Flat.logNc ha).intervalIntegrable _ _)

def linearAnti (a x : ℝ) := ((a^2+x^2)*Real.log (a^2+x^2) - (a^2+x^2))/2

theorem linear_deriv (h : 0 < a^2+x^2) :
    HasDerivAt (linearAnti a) (x * Real.log (a^2+x^2)) x := by
  have hv := (hasDerivAt_pow 2 x).const_add (a^2)
  convert ((hv.mul (hv.log h.ne')).sub hv).div_const 2 using 1
  simp only [Nat.cast_ofNat,pow_one,one_mul]
  field_simp
  ring

def translated (a b x : ℝ) :=
  linearAnti b (x-a) + a*logAnti b (x-a)

theorem translated_deriv (h : 0 < b^2+(x-a)^2) :
    HasDerivAt (translated a b) (x * Real.log (b^2+(x-a)^2)) x := by
  have h₁ := (linear_deriv h).add ((log_deriv h).const_mul a)
  convert h₁.comp x ((hasDerivAt_id' x).sub_const a) using 1
  ring

end
end VortexM2.Primitive
