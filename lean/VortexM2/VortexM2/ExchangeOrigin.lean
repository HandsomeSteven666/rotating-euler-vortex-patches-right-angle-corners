import VortexM2.ClipLoss

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

open Clip

/-- A single fixed clipping radius also covers s < r, using the reflection at 0. -/
def cover (s r t : ℝ) := fee s r t + toll s r (-t)

theorem lower_int (s r : ℝ) : IntervalIntegrable (fun t => toll s r (-t)) volume 0 Real.pi := by
  simpa only [zero_sub,sub_zero,neg_neg] using (toll_part s r 0 (-Real.pi)).comp_sub_left 0

theorem cover_int (s r : ℝ) : Integrable (cover s r) phaseMeasure :=
  (fee_int s r).add (lower_int s r).1

theorem cover_mass (hs : s ∈ Ioc 0 Real.pi) (hr : r ∈ Ioc 0 Real.pi) :
    ∫ t, cover s r t ∂phaseMeasure = 4*r := by
  change ∫ t in Ioc 0 Real.pi, cover s r t = 4*r
  rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
  unfold cover fee
  rw [intervalIntegral.integral_add ((toll_part s r _ _).add (mirror_part s r)) (lower_int s r),
    intervalIntegral.integral_add (toll_part s r _ _) (mirror_part s r),
    intervalIntegral.integral_comp_sub_left,sub_zero,show 2*Real.pi-Real.pi=Real.pi by ring,
    intervalIntegral.integral_add_adjacent_intervals (toll_part s r _ _) (toll_part s r _ _),
    intervalIntegral.integral_comp_neg,neg_zero,add_comm,
    intervalIntegral.integral_add_adjacent_intervals (toll_part s r _ _) (toll_part s r _ _),
    intervalIntegral.integral_of_le (by linarith only [Real.pi_pos] : -Real.pi ≤ 2*Real.pi),
    ← toll_mass s r hr.1]
  have he : Ioc (s-r) (s+r) ⊆ Ioc (-Real.pi) (2*Real.pi) :=
    Ioc_subset_Ioc (by linarith only [hs.1,hr.2]) (by linarith only [hs.2,hr.2])
  unfold toll
  rw [integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr he]

end
end VortexM2.Exchange
