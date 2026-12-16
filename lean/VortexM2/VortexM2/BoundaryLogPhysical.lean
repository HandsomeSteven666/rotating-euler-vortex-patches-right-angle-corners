import VortexM2.BoundaryLogScale

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

def trace (m : ℕ) (d t s x : ℝ) :=
  2*sweep m s 0 x (weight m t) - sweep m (s-d) t x 1 - sweep m (s+d) t x 1

theorem physical (hm : 2 ≤ m) (hs : Real.cos s < 1) (d t y : ℝ) :
    Primitive.physical m d t s y =
      m*(trace m d t s 1 - trace m d t s (rad m y)) := by
  have he := shell_split (by omega : 1 ≤ m) hs y (weight m t)
  rw [Primitive.physical,block hm,block hm,block hm,height_eq,flux_eq hm,trace,trace]
  unfold shell at he ⊢
  linear_combination -2*(m:ℝ)*he

theorem total (hm : 2 ≤ m) (F : ℝ → ℝ) (d : ℝ) :
    Primitive.total m F d =
      m*(∫ s, trace m d (F d) s 1 - trace m d (F d) s (rad m (F s)) ∂phaseMeasure) / d^2 := by
  rw [Primitive.total,← integral_const_mul]
  congr 1
  refine integral_congr_ae ((regular_ae d).mono ?_)
  intro s hs
  exact physical hm (Orbit.cosine_lt hs.1) _ _ _

end
end VortexM2.BoundaryLog
