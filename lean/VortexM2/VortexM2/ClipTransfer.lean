import VortexM2.ClipConvex

open Set MeasureTheory Filter
namespace VortexM2.Clip
noncomputable section
variable {d s y t x z a b r u v : ℝ} {F C : ℝ → ℝ} {m i j : ℕ}

def SourceInt (m : ℕ) (F : ℝ → ℝ) (d : ℝ) := Integrable (fun s => s * Low.density m F d s) phaseMeasure

theorem raw_int (h : Ridge.Data F) (hd : d ∈ Ioc 0 Real.pi) (hr : r ∈ Ioc 0 d)
    (hi : SourceInt m F d) : Integrable (raw m F d r) phaseMeasure := by
  have hm : ∀ᵐ s ∂phaseMeasure, ‖s‖ ≤ Real.pi :=
    (Sector.regular_ae d).mono fun s hs => by
      rw [Real.norm_eq_abs,abs_of_pos hs.1.1]
      exact hs.1.2
  have hh := (loss_int m h hd hr).bdd_mul' (f:=fun s : ℝ => s)
    measurable_id.aestronglyMeasurable hm
  unfold SourceInt at hi
  exact (hi.sub hh).congr (Eventually.of_forall fun s => (raw_eq m F d r s).symm)

theorem direct_le (m : ℕ) (C : ℝ → ℝ) (h : Ridge.Data F) (hd : d ∈ Ioc 0 Real.pi)
    (hr : r ∈ Ioc 0 d) (hs : Sector.Regular d s) :
    |exactRow m F C d s| ≤ diff (raw m F d r) C (d*Scalar.total m F d) s +
      (d+r)*loss m F d r s := by
  have he : exactRow m F C d s = (raw m F d r s - (d*Scalar.total m F d)*C s) +
      s * loss m F d r s := by rw [raw_eq,exactRow];ring
  rw [he,diff]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  have hp := (loss_range m h hd hr hs).1
  rw [abs_of_nonneg (mul_nonneg hs.1.1.le hp)]
  rcases le_total s (d+r) with hs'|hs'
  · exact mul_le_mul_of_nonneg_right hs' hp
  rw [loss,outside (Ioc_subset_Icc_self hd) hr hs hs',mul_zero,mul_zero,mul_zero]

theorem transfer (h : Ridge.Data F) (hd : d ∈ Ioc 0 Real.pi)
    (hr : r ∈ Ioc 0 d) (hi : SourceInt m F d) (hc : Integrable C phaseMeasure) :
    (∫ s, |exactRow m F C d s| ∂phaseMeasure) ≤
      score (raw m F d r) C (d*Scalar.total m F d) + (d+r)*cost m F d r := by
  have ha := diff_int (raw_int h hd hr hi) hc (d*Scalar.total m F d)
  have hb := (loss_int m h hd hr).const_mul (d+r)
  have hv : Integrable (fun s => |exactRow m F C d s|) phaseMeasure :=
    diff_int (show Integrable _ _ from hi) hc (d*Scalar.total m F d)
  rw [score,cost,← integral_const_mul,← integral_add ha hb]
  exact integral_mono_ae hv (ha.add hb) ((Sector.regular_ae d).mono fun _ hs => direct_le m C h hd hr hs)

end
end VortexM2.Clip
