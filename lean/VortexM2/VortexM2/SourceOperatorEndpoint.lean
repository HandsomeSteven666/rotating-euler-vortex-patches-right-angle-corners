import VortexM2.ConeModulus
open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2

theorem sourcePointFunctional_norm_le_mass {G : ℝ → ℝ} {Y : ℝ}
    (hG : Measurable G)
    (h0 : ∀ s∈Ioc 0 Real.pi, 0≤G s) (hY : ∀ s∈Ioc 0 Real.pi, G s≤Y)
    (hcone : ∀ s∈Ioc 0 Real.pi, G s≤5*s) (d : PhaseInterval) (hd : 0<(d:ℝ)) :
    ‖sourcePointFunctional hG h0 hY hcone d‖ ≤ normalizedSourceMass G d (G d)/5 := by
  have ht := h0 d ⟨hd,d.2.2⟩
  have hm : 0≤normalizedSourceMass G d (G d) := by
    unfold normalizedSourceMass
    exact div_nonneg (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg Real.pi_pos.le
      (fun s _ => abs_nonneg _))) (endpoint_weight_den_pos d hd).le
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  rw [sourcePointFunctional_apply,continuousSourceRow,if_neg hd.ne',Real.norm_eq_abs]
  have hbound := sourceRow_norm_le_mass hG
    (extendedPerturbation_continuous (weightedBanachEquiv h)).measurable d.2 hd ht (norm_nonneg (h:WeightedBanach)) h0 hY hcone
    (fun s hs => extendedPerturbation_abs_le (weightedBanachEquiv h) hs.1.le)
  refine hbound.trans_eq ?_
  ring

theorem clamped_sourcePointFunctional_corner_norm {G : ℝ → ℝ} {Y : ℝ}
    (hG : Measurable G)
    (h0 : ∀ s∈Ioc 0 Real.pi, 0≤G s) (hY : ∀ s∈Ioc 0 Real.pi, G s≤Y)
    (hcone : ∀ s∈Ioc 0 Real.pi, G s≤5*s)
    (h : Tendsto (fun d => G d/d) (𝓝[>] (0:ℝ)) (𝓝 1)) :
    Tendsto (fun d => ‖sourcePointFunctional hG h0 hY hcone (clampPhase d)‖)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hM := (normalizedSourceMass_corner_limit hG h0 hY hcone h).div_const 5
  simp only [zero_div] at hM
  refine squeeze_zero_norm' ?_ hM
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds Real.pi_pos).filter_mono nhdsWithin_le_nhds]
    with d hd hdp
  have hp : 0<d := hd
  let p : PhaseInterval := ⟨d,hp.le,hdp.le⟩
  have hc : clampPhase d=p := clampPhase_at_interval p
  rw [Real.norm_eq_abs,hc]
  rw [abs_of_nonneg (norm_nonneg (sourcePointFunctional hG h0 hY hcone p))]
  exact sourcePointFunctional_norm_le_mass hG h0 hY hcone p hp

#print axioms sourcePointFunctional_norm_le_mass
#print axioms clamped_sourcePointFunctional_corner_norm
end VortexM2
