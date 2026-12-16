import VortexM2.ShelfSmall
import VortexM2.ShelfPrincipal

open Set MeasureTheory Filter
namespace VortexM2.Shelf
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Axis

theorem inside {C : ℝ → ℝ} (hi : Clip.SourceInt m F d)
    (ha : direct m F d ≤ |d * Scalar.total m F d| * u) (hc : Integrable C phaseMeasure ∧ (∫ s, |C s| ∂phaseMeasure) ≤ v) :
    (∫ s, |Clip.exactRow m F C d s| ∂phaseMeasure) ≤ |d * Scalar.total m F d| * (u+v) := by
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

theorem small2 (hd : d ∈ Region 2) :
    (∫ s, |Dozen.defect d s| ∂phaseMeasure) ≤ |d * Dozen.B d| * (17/20) := by
  have hi := Clip.source2 d (phase hd)
  exact (inside hi (principal2 hd hi) (blend hd)).trans_eq
    (by rw [show (3:ℝ)/4+1/10 = 17/20 by norm_num])

theorem small3 (hd : d ∈ Region 3) :
    (∫ s, |Solo.defect d s| ∂phaseMeasure) ≤ |d * Solo.B d| * (17/20) := by
  have hi := Clip.source3 d (phase hd)
  have he : Solo.defect d = Clip.exactRow 3 Solo.F (Clip.single d) d := by
    funext s
    rw [Solo.defect,Clip.exactRow,Clip.single,mul_assoc (d*Solo.B d)]
  rw [he]
  exact (inside hi (principal3 hd hi) (single hd)).trans_eq
    (by rw [show (21:ℝ)/25+1/100 = 17/20 by norm_num])

end
end VortexM2.Shelf
