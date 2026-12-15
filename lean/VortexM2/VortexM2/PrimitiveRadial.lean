import VortexM2.PrimitiveRoots

open Set MeasureTheory Filter
namespace VortexM2.Primitive
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ}

theorem rad_sq (m : ℕ) (y : ℝ) : (rad m y)^2 = weight m y := by
  rw [rad,pow_two,← Real.exp_add,weight]
  congr 1
  ring

theorem dr (m : ℕ) (y : ℝ) :
    HasDerivAt (rad m) (-(rad m y)/(m:ℝ)) y := by
  convert ((hasDerivAt_id' y).div_const (m:ℝ)).neg.exp using 1
  unfold rad
  ring

def member (m k : ℕ) (s t y : ℝ) :=
  -(m:ℝ) * translated (center m k s t).re (center m k s t).im (rad m y)

theorem member_deriv {k : ℕ} (hm : 1 ≤ m) (hk : k ∈ Finset.range m)
    (hs : Real.cos s < 1) (t y : ℝ) :
    HasDerivAt (member m k s t) (weight m y * Real.log (sq m k s t y)) y := by
  have hp := sq_pos hm hk hs t y
  have hv : (m:ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  unfold sq at hp ⊢
  convert ((translated_deriv hp).comp y (dr m y)).const_mul (-(m:ℝ)) using 1
  rw [← rad_sq]
  field_simp
  ring

def primitive (m : ℕ) (s t y : ℝ) := ∑ k ∈ Finset.range m, member m k s t y

theorem deriv (hm : 1 ≤ m) (hs : Real.cos s < 1) (t y : ℝ) :
    HasDerivAt (primitive m s t) (weight m y * poly s t y) y := by
  rw [logs hm hs,Finset.mul_sum]
  unfold primitive
  apply HasDerivAt.sum
  exact fun i hi => member_deriv hm hi hs t y

theorem poly_cont (hs : Real.cos s < 1) (t : ℝ) : Continuous (poly s t) := by
  have hv := (continuous_const : Continuous (fun _ : ℝ => t)).sub continuous_id'
  exact (continuous_const.sub (continuous_const.add continuous_id')).add
    ((((Real.continuous_cosh.comp hv).sub continuous_const)).log
      (fun _ => kernelN_ne_of_cos_lt hs _))

def block (m : ℕ) (s t b : ℝ) := primitive m s t b - primitive m s t 0

theorem block_eq (hm : 1 ≤ m) (hs : Real.cos s < 1) (t b : ℝ) :
    (∫ y in (0:ℝ)..b, weight m y * poly s t y) = block m s t b :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => deriv hm hs t y)
    (((weight_cont m).mul (poly_cont hs t)).intervalIntegrable _ _)

end
end VortexM2.Primitive
