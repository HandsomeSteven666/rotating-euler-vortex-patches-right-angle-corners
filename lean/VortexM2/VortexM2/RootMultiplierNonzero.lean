import VortexM2.LocalizedSourcePoint

namespace VortexM2
open Filter Set
open scoped Topology

theorem rootMultiplier_ne_zero_of_source_localization
    (x : WeightedBanach) (hx : x∈newCenter_domain) (hz : newCenter_residualExtension x = 0)
    (A : WeightedBanach →L[ℝ] WeightedBanach)
    (hA : ‖newtonDerivative A (newCenter_derivativeExtension x)‖ ≤ contractionCap)
    (d : PhaseInterval) (hd : d ≠ zeroPhase)
    (hS : Tendsto (fun n => newCenter_sourceGraphOperator x hx (phaseBumpSeq d hd n)) atTop (𝓝 0)) :
    newCenter_multiplierMap x hx d ≠ 0 := by
  intro hm
  let S := newCenter_sourceGraphOperator x hx
  let m := newCenter_multiplierMap x hx
  have hnorm : ‖x‖ ≤ radius := hx
  have hzero : newCenter_residualGraph x hx = 0 := by
    rw [newCenter_residualExtension,dif_pos hnorm] at hz
    exact hz
  have hcorr : residualCorrectionMap x hx = 0 := by
    ext t
    change (t:ℝ)*(newCenter_residualGraph x hx).1 t = 0
    rw [hzero]
    simp
  have hD : newCenter_derivativeExtension x = S - weightedMultiply m := by
    rw [newCenter_derivativeExtension,dif_pos hnorm,
      newCenter_derivativeCandidate,hcorr,newCenter_principalDerivative]
    have hMz : weightedMultiply (0 : C(PhaseInterval,ℝ)) = 0 := by
      ext y t
      simp [weightedMultiply_apply]
    rw [hMz]; ext h t; simp [ContinuousLinearMap.sub_apply, S, m]
  have hM := weightedMultiply_phaseBumpSeq_tendsto m d hd hm
  apply no_approximate_unit_kernel_of_contraction A (newCenter_derivativeExtension x)
    hA (by norm_num [contractionCap]) (phaseBumpSeq d hd) (phaseBumpSeq_norm d hd)
  rw [hD]
  change Tendsto (fun n => S (phaseBumpSeq d hd n) - weightedMultiply m (phaseBumpSeq d hd n)) atTop (𝓝 0)
  simpa only [sub_zero] using hS.sub hM

#print axioms rootMultiplier_ne_zero_of_source_localization
end VortexM2
