import VortexM2.FoldBlend

open Set MeasureTheory Filter
namespace VortexM2.Fold
noncomputable section
open Clip
variable {d s t y z x δ r a b : ℝ} {F P C : ℝ → ℝ} {m i j : ℕ}

theorem triangle (A B w x : ℝ) : |w - x*A| ≤ |w-x*B| + |x| * |A-B| := by
  rw [← abs_mul,show w-x*A = (w-x*B)-x*(A-B) by ring]
  exact abs_sub _ _

theorem apply_gap {D : ℝ → ℝ} (h : Ridge.Data F) (hd : d ∈ Ioc 0 Real.pi)
    (hi : SourceInt m F d) (hz : z ∈ Icc 0 1) (hg : Gap C D δ)
    (hr : ∃ r p a b, Bounds m F D d z r p a b) :
    (∫ s, |exactRow m F C d s| ∂phaseMeasure) ≤ |d * Scalar.total m F d| * (z+δ) := by
  obtain ⟨r,p,a,b,he⟩ := hr
  have hb := check h hd hz hi hg.approx_int (endpoints h hd hi hg.approx_int he)
  let x := d * Scalar.total m F d
  have ha : Integrable (fun s => |exactRow m F C d s|) phaseMeasure :=
    diff_int (show Integrable _ _ from hi) hg.exact_int x
  have hd' : Integrable (fun s => |exactRow m F D d s|) phaseMeasure :=
    diff_int (show Integrable _ _ from hi) hg.approx_int x
  have hh : Integrable (fun s => |x| * |C s-D s|) phaseMeasure :=
    (hg.exact_int.sub hg.approx_int).abs.const_mul _
  refine (integral_mono ha (hd'.add'' hh) (fun s => triangle (C s) (D s)
    (s * Low.density m F d s) x)).trans ?_
  rw [integral_add hd' hh,integral_const_mul,mul_add]
  exact add_le_add hb (mul_le_mul_of_nonneg_left hg.bound (abs_nonneg _))

end
end VortexM2.Fold
