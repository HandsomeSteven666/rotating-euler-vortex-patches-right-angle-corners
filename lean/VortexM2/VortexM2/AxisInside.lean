import VortexM2.AxisDeposit
import VortexM2.AxisCorrection

open Set MeasureTheory Filter
namespace VortexM2.Axis
noncomputable section
open Sector
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

theorem inside {C : ℝ → ℝ} (hi : Clip.SourceInt m F d)
    (ha : direct m F d ≤ |d * Scalar.total m F d| * (4/5)) (hc : negligible C) :
    (∫ s, |Clip.exactRow m F C d s| ∂phaseMeasure) ≤ |d * Scalar.total m F d| * (801/1000) := by
  let k := d * Scalar.total m F d
  have hj : Integrable (fun s => |Clip.exactRow m F C d s|) phaseMeasure :=
    Clip.diff_int (show Integrable _ _ from hi) hc.1 k
  have hh := hc.1.abs.const_mul |k|
  unfold Clip.SourceInt at hi
  refine (integral_mono hj (hi.abs.add'' hh) ?_).trans ?_
  · intro s
    change |s * Low.density m F d s - k*C s| ≤ |s * Low.density m F d s| + |k| * |C s|
    rw [← abs_mul]
    exact abs_sub _ _
  rw [integral_add hi.abs hh,integral_const_mul]
  unfold direct at ha
  unfold k at *
  linarith only [ha,mul_le_mul_of_nonneg_left hc.2 (abs_nonneg (d * Scalar.total m F d))]

theorem small_phase (hd : d ∈ Zone) : d ∈ Ioc 0 Real.pi := Arc.phase (Corner.inner (half_zone hd))

theorem inner2 (hf : Ridge.Data Scalar.old) (hd : d ∈ Zone) :
    (∫ s, |Dozen.defect d s| ∂phaseMeasure) ≤ |d * Dozen.B d| * (801/1000) := by
  have hi := Clip.source2 d (small_phase hd)
  have hx := half_zone hd
  exact inside hi (direct_le hx (mass2 hx) (direct2 hd hi)) (blend hf hd)

theorem inner3 (hf : Ridge.Data Solo.F) (hd : d ∈ Zone) :
    (∫ s, |Solo.defect d s| ∂phaseMeasure) ≤ |d * Solo.B d| * (801/1000) := by
  have hi := Clip.source3 d (small_phase hd)
  have hx := half_zone hd
  have he : Solo.defect d = Clip.exactRow 3 Solo.F (Clip.single d) d := by
    funext s
    rw [Solo.defect,Clip.exactRow,Clip.single,mul_assoc (d*Solo.B d)]
  rw [he]
  exact inside hi (direct_le hx (mass3 hf hx) (direct3 hd hi)) (single hf hd)

end
end VortexM2.Axis
