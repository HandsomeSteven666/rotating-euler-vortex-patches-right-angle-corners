import VortexM2.BoundaryLogRatio

open Set MeasureTheory
namespace VortexM2

theorem initial_archive_forcing_formula {d : ℝ} (hd : d∈Ioo (0:ℝ) Real.pi) :
    let G := initialNewtonProfile
    let t := G d
    initialTraceForcing d =
      (1/(4*Real.pi))*
        ((∫ s in (0:ℝ)..Real.pi,
          ((1-s/Real.pi)*monoExpr newCoefficients (centerZ s))*
            (Real.exp (-G s)*(Real.log (kernelDplus d t s (G s))-
              Real.log (kernelDminus d t s (G s))))) -
        deriv G d*(∫ s in (0:ℝ)..Real.pi, Real.exp (-G s)*kernelW d t s (G s))) := by
  intro G t
  have hzero : ‖(0:WeightedBanach)‖ ≤ radius := by simp [radius]
  have hp := (clamped_new_center_margin (weightedBanachEquiv (0 : WeightedBanach)) (by exact hzero)).2.2
  have ht : 0≤t := (hp d hd.1 hd.2.le).le
  unfold initialTraceForcing
  rw [initial_angular_boundary_ratio hd ht]
  unfold boundaryMultiplier
  ring

#print axioms initial_archive_forcing_formula
end VortexM2
