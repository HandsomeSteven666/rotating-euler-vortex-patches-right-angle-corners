import VortexM2.PoleIntegral
import VortexM2.PoleEndpoint
import VortexM2.CeilingAbsolute

open Set MeasureTheory Filter
namespace VortexM2.Pole
open Sector Low Ceiling
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

theorem strong4 (hd : d ∈ CapArc) : 1149/10000 ≤ diag 4 center d := by
  have hp := domain hd
  have hG := (Low.profile Arc.shape4.small Low.mem).cont.measurable
  have hi : Integrable (fun s => density s *
      kernelW d (center d) s (center s)) phaseMeasure := by
    refine (kernelWEnvelope_intervalIntegrable d |center d| (9/5)).1.mono'
      (((weight_cont 4).measurable.comp hG).mul
        (measurable_kernelW_phase d (center d) hG)).aestronglyMeasurable ?_
    filter_upwards [regular_ae d] with s hs
    exact Sector.hw ⟨hp.1.le,hp.2⟩ hs le_rfl (Arc.box Arc.shape4 hs.1).1 (Arc.box Arc.shape4 hs.1).2.1
  obtain ⟨hj,he⟩ := cost_coord
  have hf := integrable hp
  have hx := Ceiling.scale_mono (show Real.pi ∈ Ioc 0 Real.pi from ⟨Real.pi_pos,le_rfl⟩) hp
  rw [show endpointWeight Real.pi = 1 by
        rw [endpointWeight,div_self Real.pi_ne_zero,Real.log_one,add_zero],mul_one] at hx
  rw [Low.diag,if_neg hp.1.ne',le_div_iff₀ (Ceiling.scale_pos hp),
    Sector.boundary,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  apply le_trans _ (integral_mono_ae (hf.add hj) hi ?_)
  · simp only [Pi.add_apply]
    rw [integral_add hf hj,he]
    linarith only [mul_le_mul_of_nonneg_right hx Real.pi_pos.le,
      pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2, Real.pi_gt_d4, angular_floor hp]
  filter_upwards [regular_ae d] with s hs
  exact point hd hs

theorem lower4 (hd : d ∈ CapArc) : 114/1000 ≤ diag 4 center d :=
  (show (114:ℝ)/1000 ≤ 1149/10000 by norm_num).trans (strong4 hd)

#print axioms strong4
#print axioms lower4

end
end VortexM2.Pole
