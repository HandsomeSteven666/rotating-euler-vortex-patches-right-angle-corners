import VortexM2.ArcIntegral

open Set MeasureTheory Filter
namespace VortexM2.Arc
open Sector Low
noncomputable section
variable {m : ℕ} {d t s y z x u v a b : ℝ} {c : List ℚ} {p : List ℤ}

theorem boundary_le (hm : 3 ≤ m) (hc : Shape c) (hd : d ∈ Inner) :
    114/1000*(d*endpointWeight d) ≤ boundary m (graph c 0) d (graph c 0 d) := by
  have hG := (Low.profile hc.small mem).cont.measurable
  have hi : Integrable (fun s => weight m (graph c 0 s) *
      kernelW d (graph c 0 d) s (graph c 0 s)) phaseMeasure := by
    refine (kernelWEnvelope_intervalIntegrable d |graph c 0 d| (9/5)).1.mono'
      (((weight_cont m).measurable.comp hG).mul
        (measurable_kernelW_phase d (graph c 0 d) hG)).aestronglyMeasurable ?_
    filter_upwards [regular_ae d] with s hs
    exact hw ⟨hd.1.le,(phase hd).2⟩ hs le_rfl (box hc hs.1).1 (box hc hs.1).2.1
  obtain ⟨hf,he⟩ := total hd
  refine he.trans (mul_le_mul_of_nonneg_left (integral_mono_ae hf hi ?_) (by positivity))
  filter_upwards [regular_ae d] with s hs
  exact point hm hc hd hs

theorem lower (hm : 3 ≤ m) (hc : Shape c) (hd : d ∈ Inner) :
    114/1000 ≤ diag m (graph c 0) d := by
  have hl : 0 < endpointWeight d := by linarith only [credit hd]
  rw [Low.diag,if_neg hd.1.ne',le_div_iff₀ (mul_pos hd.1 hl)]
  exact boundary_le hm hc hd

theorem lower3 (hd : d ∈ Inner) : 88/1000 ≤ |diag 3 (graph c3 0) d| :=
  le_trans (by norm_num : (88:ℝ)/1000 ≤ 114/1000)
    ((lower (by decide : 3 ≤ 3) shape3 hd).trans (le_abs_self _))

theorem lower4 (hd : d ∈ Inner) : 114/1000 ≤ |diag 4 (graph c4 0) d| :=
  (lower (by decide : 3 ≤ 4) shape4 hd).trans (le_abs_self _)

#print axioms lower3
#print axioms lower4

end
end VortexM2.Arc
