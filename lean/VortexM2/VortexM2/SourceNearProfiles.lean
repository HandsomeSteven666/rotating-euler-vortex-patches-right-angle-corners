import VortexM2.UniformEnvelope
open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2

theorem normalizedSourceMass_profile_near_bound {G H : ℝ → ℝ} {d η Y : ℝ}
    (hH : Measurable H) (hd : 0<d) (hdπ : 5*d≤Real.pi)
    (ht : H d≤2*d)
    (h0 : ∀ s∈Ioc 0 Real.pi, 0≤H s) (hY : ∀ s∈Ioc 0 Real.pi, H s≤Y)
    (hcone : ∀ s∈Ioc 0 Real.pi, H s≤5*s) (hrel : |H d-G d|≤η*d) :
    normalizedSourceMass H d (H d) ≤ (1/(4*Real.pi))*
      (15*kernelUyCap*(|1-G d/d|+η)+endpointResidualConstant/endpointWeight d) := by
  have hs : d∈Ioc 0 Real.pi := ⟨hd,by linarith [Real.pi_pos]⟩
  have hh0 := h0 d hs
  let F := (1/(4*Real.pi))*(∫ s in (0:ℝ)..Real.pi, sourceRowMassDensity H d (H d) s)
  have hf : 0≤F := mul_nonneg (by positivity) (intervalIntegral.integral_nonneg Real.pi_pos.le (fun s _ => abs_nonneg _))
  have hm := source_mass_integral_endpoint hH hd hdπ hh0 ht h0 hY hcone
  have hh := normalize_any_endpoint_bound hd hdπ (F:=F) (t:=H d) (by
    rw [abs_of_nonneg hf]
    exact mul_le_mul_of_nonneg_left hm (by positivity))
  change normalizedSourceMass H d (H d)≤_
  have hpos : 0<d^2*endpointWeight d := endpoint_weight_den_pos (⟨d,hd.le,hs.2⟩ : PhaseInterval) hd
  rw [abs_of_nonneg (div_nonneg hf hpos.le)] at hh
  refine hh.trans ?_
  have dh₂ : |H d/d-G d/d|≤η := by
    rw [←sub_div,abs_div,abs_of_pos hd]
    exact (div_le_iff₀ hd).mpr hrel
  have hgo : |1-H d/d|≤|1-G d/d|+η := by
    have hh := abs_add_le (1-G d/d) (G d/d-H d/d)
    rw [sub_add_sub_cancel,abs_sub_comm (G d/d) (H d/d)] at hh
    exact hh.trans (add_le_add_left dh₂ _)
  have hquo : 0≤H d/d := div_nonneg hh0 hd.le
  have hquo' : H d/d≤2 := (div_le_iff₀ hd).mpr (by simpa [mul_comm] using ht)
  have hquad : |1-(H d/d)^2|≤3*(|1-G d/d|+η) := by
    rw [show 1-(H d/d)^2=(1-H d/d)*(1+H d/d) by ring,abs_mul,abs_of_nonneg (by linarith : 0≤1+H d/d)]
    exact mul_le_mul hgo (by linarith : 1+H d/d≤3) (by linarith) (by linarith [abs_nonneg (1-H d/d)])
      |>.trans_eq (by ring)
  have hconst : 0≤5*kernelUyCap := by unfold kernelUyCap; positivity
  have ha := mul_le_mul_of_nonneg_left hquad hconst
  have hb := add_le_add_right ha (endpointResidualConstant/endpointWeight d)
  have hc := mul_le_mul_of_nonneg_left hb (show 0≤1/(4*Real.pi) by positivity)
  exact hc.trans_eq (by ring)

#print axioms normalizedSourceMass_profile_near_bound
end VortexM2
