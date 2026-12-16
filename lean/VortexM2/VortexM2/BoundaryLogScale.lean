import VortexM2.BoundaryLogOrbit

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

theorem sweep_split (hm : 1 ≤ m) (hs : Real.cos s < 1) (y w : ℝ) :
    sweep m s 0 (rad m y) w = w*sweep m s 0 (rad m y) 1 +
      (1-w)/2*(rad m y)^2*Primitive.poly s 0 y := by
  rw [Primitive.logs hm hs,sweep,sweep,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => split (Primitive.center m k s 0) _ _

theorem shell_split (hm : 1 ≤ m) (hs : Real.cos s < 1) (y w : ℝ) :
    shell m s 0 (rad m y) w = w*shell m s 0 (rad m y) 1 +
      (1-w)/2*(Primitive.poly s 0 0 - weight m y*Primitive.poly s 0 y) := by
  have he := sweep_split hm hs 0 w
  rw [Orbit.rad_zero] at he
  rw [shell,he,sweep_split hm hs,shell,← Primitive.rad_sq]
  ring

theorem height_eq (m : ℕ) (t : ℝ) : height m t = (m:ℝ)/2*(1-weight m t) := by
  rw [height,div_div_eq_mul_div]
  ring

theorem flux_eq (hm : 2 ≤ m) (s y : ℝ) :
    Primitive.fluxCol m s y = weight m y * Primitive.poly s 0 y -
      Primitive.poly s 0 0 + 2 * shell m s 0 (rad m y) 1 := by
  have hp : (m:ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [Primitive.fluxCol,height_eq,block hm,Tail.rate,Primitive.rad_sq]
  field_simp
  ring

end
end VortexM2.BoundaryLog
