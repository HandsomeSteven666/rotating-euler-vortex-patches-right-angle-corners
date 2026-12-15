import VortexM2.LongArcIntegral

open Set MeasureTheory Filter
namespace VortexM2.LongArc
open Sector Low
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {c : List ℚ}

theorem diag_lower (hm : 3 ≤ m) (hc : Arc.Shape c) (h1 : b ≤ 1) (h2 : Peak c b)
    (h3 : Line m c w u v) (h4 : 0 ≤ w) (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : d ∈ Domain)
    (hk : a*endpointWeight d*(4*Real.pi) ≤ coeff w u v b d) :
    a ≤ diag m (graph c 0) d := by
  have hG := (Low.profile hc.small mem).cont.measurable
  have hi : Integrable (fun s => weight m (graph c 0 s) *
      kernelW d (graph c 0 d) s (graph c 0 s)) phaseMeasure := by
    refine (kernelWEnvelope_intervalIntegrable d |graph c 0 d| (9/5)).1.mono'
      (((weight_cont m).measurable.comp hG).mul
        (measurable_kernelW_phase d (graph c 0 d) hG)).aestronglyMeasurable ?_
    filter_upwards [regular_ae d] with s hs
    exact hw ⟨hd.1.le,(Ceiling.phase hd).2⟩ hs le_rfl (Arc.box hc hs.1).1 (Arc.box hc hs.1).2.1
  obtain ⟨hf,he⟩ := total b h4 hu hv hd
  rw [Low.diag,if_neg hd.1.ne',le_div_iff₀ (Ceiling.scale_pos (Ceiling.phase hd)),
    Sector.boundary,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  have ht : a*(d*endpointWeight d)*(4*Real.pi) ≤ coeff w u v b d*d := by
    linarith only [mul_le_mul_of_nonneg_right hk hd.1.le]
  refine ht.trans (he.trans (integral_mono_ae hf hi ?_))
  filter_upwards [regular_ae d] with s hs
  exact point hm hc h1 h2 h3 hd hs

end
end VortexM2.LongArc
