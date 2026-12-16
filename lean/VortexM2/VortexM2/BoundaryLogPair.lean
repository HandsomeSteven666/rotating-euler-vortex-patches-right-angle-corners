import VortexM2.BoundaryLogAxis

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

theorem mirror (hm : 1 ≤ m) (ht : 0 ≤ t) (s : ℝ) :
    sweep m (2*Real.pi-s) t 1 1 = sweep m s t 1 1 := by
  have hp : (m:ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [rim,rim,← Finset.sum_range_reflect (fun k => part (rad m t) (Orbit.angle m k s)) m]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hj := Finset.mem_range.mp hk
  have he : Orbit.angle m (m-1-k) s = 2*Real.pi-Orbit.angle m k (2*Real.pi-s) := by
    rw [Orbit.angle,Orbit.angle,Nat.cast_sub (by omega : k ≤ m-1),Nat.cast_sub hm,Nat.cast_one]
    field_simp
    ring
  rw [he,folded (radius m ht)]

theorem pair (hm : 1 ≤ m) (ht : 0 ≤ t) (d : ℝ) :
    (∫ s in (0:ℝ)..Real.pi, sweep m (s-d) t 1 1 + sweep m (s+d) t 1 1) = 0 := by
  let g := fun s => sweep m (s-d) t 1 1
  have hi : Continuous g := (sweep_cont m ht).comp (continuous_id.sub continuous_const)
  have he (s : ℝ) : sweep m (s+d) t 1 1 = g (2*Real.pi-s) := by
    unfold g
    rw [← mirror hm ht (s+d),show 2*Real.pi-(s+d) = 2*Real.pi-s-d by ring]
  have hh := intervalIntegral.integral_comp_sub_left
    (a:=(0:ℝ)) (b:=Real.pi) g (2*Real.pi)
  rw [show 2*Real.pi-Real.pi=Real.pi by ring,sub_zero] at hh
  have hj : Continuous (fun s => g (2*Real.pi-s)) :=
    hi.comp (continuous_const.sub continuous_id)
  simp_rw [he]
  rw [intervalIntegral.integral_add (hi.intervalIntegrable _ _) (hj.intervalIntegrable _ _),
    hh,intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable _ _)
      (hi.intervalIntegrable _ _)]
  exact full hm ht d

theorem half (hm : 1 ≤ m) (ht : 0 ≤ t) :
    (∫ s in (0:ℝ)..Real.pi, sweep m s t 1 1) = 0 := by
  have he := pair hm ht 0
  simp only [sub_zero,add_zero,← two_mul,intervalIntegral.integral_const_mul] at he
  exact (mul_eq_zero.mp he).resolve_left two_ne_zero

end
end VortexM2.BoundaryLog
