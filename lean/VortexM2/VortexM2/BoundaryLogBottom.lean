import VortexM2.BoundaryLogZero

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

theorem anchor (hm : 1 ≤ m) (w : ℝ) :
    Vanishes (fun s => sweep m s 0 1 w) := by
  have h := vanish ((sweep_cont m (le_refl 0)).intervalIntegrable _ _) (half hm le_rfl)
  refine ((h.scale w).sub (base_zero.scale (-(1-w)/2))).replace ?_
  intro s hs
  have he := sweep_split hm (Orbit.cosine_lt hs) 0 w
  rw [Orbit.rad_zero,one_pow,mul_one] at he
  rw [he]
  ring

theorem bottom (hm : 1 ≤ m) (ht : 0 ≤ t) (d : ℝ) :
    Vanishes (fun s => trace m d t s 1) := by
  have hf := sweep_cont m ht
  have hi : Continuous (fun s => sweep m (s-d) t 1 1 + sweep m (s+d) t 1 1) :=
    (hf.comp (continuous_id.sub continuous_const)).add
      (hf.comp (continuous_id.add continuous_const))
  have hh := vanish (hi.intervalIntegrable _ _) (pair hm ht d)
  refine (((anchor hm (weight m t)).scale 2).sub hh).replace ?_
  intro s _
  rw [trace]
  ring

theorem eval (hm : 2 ≤ m) (hd : d ∈ Ioc 0 Real.pi) (s : ℝ) (hs : Regular d s)
    (t y : ℝ) :
    Sector.inner m d s y t =
      m*(trace m d t s 1 - trace m d t s (rad m y)) := by
  rw [Primitive.physical_eq (by omega : 1 ≤ m) hd hs,physical hm (Orbit.cosine_lt hs.1)]

end
end VortexM2.BoundaryLog
