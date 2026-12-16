import VortexM2.PrimitiveFlux

open Set MeasureTheory Filter
namespace VortexM2.Orbit
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m k n j : ℕ}

def turn (a b r : ℝ) := Real.arctan ((1-r)*b/((1-a)*(1+r)))

theorem turn_eq (ha : a < 1) (hc : a^2+b^2 = 1) (hr : 0 < r) :
    Real.arctan ((1-a)/b) - Real.arctan ((r-a)/b) = turn a b r := by
  by_cases hb : b = 0
  · simp [turn,hb]
  have hp := sub_pos.mpr ha
  have he : 1 + (1-a)/b*((r-a)/b) = (1-a)*(1+r)/b^2 := by
    field_simp
    linear_combination b^2 * hc
  have hu : 0 < 1 + (1-a)/b*((r-a)/b) := by rw [he]; positivity
  have hl : (1-a)/b*(-((r-a)/b)) < 1 := by
    rw [mul_neg]
    linarith only [hu]
  rw [sub_eq_add_neg,← Real.arctan_neg,Real.arctan_add hl,mul_neg,sub_neg_eq_add,he,turn]
  congr 1
  field_simp
  ring

def term (a b r : ℝ) :=
  (a^2-b^2)*(Real.log (b^2+(r-a)^2)-Real.log (2*(1-a))) +
    2*a*(r-1) + 4*a*b*turn a b r

theorem term_eq (ha : a < 1) (hc : a^2+b^2 = 1) (hr : 0 < r) :
    1 - r^2 + r^2*Real.log (b^2+(r-a)^2) - Real.log (b^2+(1-a)^2) -
      2*(Primitive.translated a b r - Primitive.translated a b 1) =
    term a b r := by
  unfold term Primitive.translated Primitive.linearAnti Primitive.logAnti
  rw [← turn_eq ha hc hr,← congrArg Real.log (show b^2+(1-a)^2 = 2*(1-a) by linarith only [hc])]
  ring

end
end VortexM2.Orbit
