import VortexM2.PrimitiveRadial

open Set MeasureTheory Filter
namespace VortexM2.Primitive
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ}

theorem poly_zero (s y : ℝ) : poly s 0 y = Real.log 2-y+Real.log (kernelN s y) := by
  rw [poly,zero_add,zero_sub,kernelN,Real.cosh_neg,kernelN]

theorem poly_deriv (hs : Real.cos s < 1) (y : ℝ) :
    HasDerivAt (poly s 0) (kernelU s y - 2) y := by
  have hn : HasDerivAt (kernelN s) (Real.sinh y) y := (Real.hasDerivAt_cosh y).sub_const _
  rw [show poly s 0 = _ from funext (poly_zero s)]
  convert ((hasDerivAt_id' y).const_sub (Real.log 2)).add
    (hn.log (kernelN_ne_of_cos_lt hs y)) using 1
  unfold kernelU
  ring

def baseAnti (m : ℕ) (s y : ℝ) :=
  2*height m y + weight m y * poly s 0 y + Tail.rate m * primitive m s 0 y

theorem base_deriv (hm : 1 ≤ m) (hs : Real.cos s < 1) (y : ℝ) :
    HasDerivAt (baseAnti m s) (Tail.mass m s y) y := by
  convert (((dh hm y).const_mul 2).add ((dw m y).mul (poly_deriv hs y))).add
    ((deriv hm hs 0 y).const_mul (Tail.rate m)) using 1
  unfold Tail.mass Tail.rate
  ring

def fluxCol (m : ℕ) (s b : ℝ) :=
  2*height m b + weight m b * poly s 0 b - poly s 0 0 + Tail.rate m * block m s 0 b

theorem flux_col (hm : 1 ≤ m) (hs : Real.cos s < 1) (b : ℝ) :
    Tail.base m s b = fluxCol m s b := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=b)
    (fun y _ => base_deriv hm hs y) ((Tail.mass_cont m hs).intervalIntegrable _ _)
  rw [Tail.base,he,baseAnti,baseAnti,fluxCol,block,
    show height m 0 = 0 by simp [height,weight],show weight m 0 = 1 by simp [weight]]
  ring

theorem wave (s d t y : ℝ) :
    kernelW d t s y = 2*poly s 0 y - poly (s-d) t y - poly (s+d) t y := by
  rw [poly_zero,poly,poly,kernelW,kernelN,kernelN,kernelN,kernelDminus,kernelDplus]
  ring

end
end VortexM2.Primitive
