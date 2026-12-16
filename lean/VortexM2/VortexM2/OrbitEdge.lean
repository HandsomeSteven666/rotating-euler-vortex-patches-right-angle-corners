import VortexM2.OrbitFlux

open Set MeasureTheory Filter
namespace VortexM2.Orbit
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m k n j : ℕ}

open Primitive (rad)

def gap (c x : ℝ) := (1-x)^2 + 2*x*(1-c)

def rim (m : ℕ) (s r : ℝ) :=
  r^2 * (1 + (1-(r^m)^2)/gap (Real.cos s) (r^m)) - 1

theorem radial (hm : 1 ≤ m) (y : ℝ) : (rad m y)^m = Real.exp (-y) := by
  have h₀ : (m:ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [Primitive.rad,← Real.exp_nat_mul,mul_neg,mul_div_cancel₀ _ h₀]

theorem gap_eq (s y : ℝ) :
    gap (Real.cos s) (Real.exp (-y)) = 2 * Real.exp (-y) * kernelN s y := by
  rw [gap,kernelN,Real.cosh_eq,Real.exp_neg]
  have hp := Real.exp_pos y
  field_simp
  ring

theorem rim_eq (hm : 1 ≤ m) (s y : ℝ) :
    Tail.edge m s y = rim m s (rad m y) := by
  have he : 1-(Real.exp (-y))^2 = 2*Real.exp (-y)*Real.sinh y := by
    rw [Real.sinh_eq,Real.exp_neg]
    have hp := Real.exp_pos y
    field_simp
    ring
  rw [Tail.edge,Tail.mass,kernelU,rim,Primitive.rad_sq,radial hm,gap_eq,he,
    mul_div_mul_left _ _ (by positivity : 2*Real.exp (-y) ≠ 0)]

theorem edge (hm : 1 ≤ m) (s : ℝ) (F : ℝ → ℝ) :
    Moments.edge m F s = rim m s (rad m (F s)) := rim_eq hm _ _

end
end VortexM2.Orbit
