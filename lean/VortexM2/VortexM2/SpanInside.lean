import VortexM2.SpanDirect
import VortexM2.SpanCorrection

open Set MeasureTheory Filter
namespace VortexM2.Span
noncomputable section
open Sector Axis
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

theorem inside {C : ℝ → ℝ} (hi : Clip.SourceInt m F d)
    (ha : direct m F d ≤ |d * Scalar.total m F d| * (4/5)) (hc : small_cost C) :
    (∫ s, |Clip.exactRow m F C d s| ∂phaseMeasure) ≤ |d * Scalar.total m F d| * (33/40) := by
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

theorem inner2 (hf : Ridge.Data Scalar.old) (hd : d ∈ range) :
    (∫ s, |Dozen.defect d s| ∂phaseMeasure) ≤ |d * Dozen.B d| * (33/40) := by
  have hi := Clip.source2 d (phase (include_range hd))
  exact inside hi (direct2 hd hi) (blend hf hd)

theorem inner3 (hf : Ridge.Data Solo.F) (hd : d ∈ range) :
    (∫ s, |Solo.defect d s| ∂phaseMeasure) ≤ |d * Solo.B d| * (33/40) := by
  have hi := Clip.source3 d (phase (include_range hd))
  have he : Solo.defect d = Clip.exactRow 3 Solo.F (Clip.single d) d := by
    funext s
    rw [Solo.defect,Clip.exactRow,Clip.single,mul_assoc (d*Solo.B d)]
  rw [he]
  exact inside hi (direct3 hf hd hi) (single hf hd)

end
end VortexM2.Span
