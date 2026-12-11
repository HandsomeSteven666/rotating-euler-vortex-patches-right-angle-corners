import VortexM2.FourSectorBoundaryLimit

open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2

theorem initial_angular_boundary_identity {d t : ℝ} (hd : d∈Ioo (0:ℝ) Real.pi) (ht : 0≤t) :
    fderiv ℝ (polarStreamResidual initialNewtonProfile) (d,t) (1,0) =
    -(1/(2*Real.pi))*(∫ s in (0:ℝ)..Real.pi,
      ((1-s/Real.pi)*monoExpr newCoefficients (centerZ s))*
        (Real.exp (-initialNewtonProfile s)*signedPolarBoundaryLog d t s)) := by
  let z := expPolar (t/2) (d/2)
  let v := ((1/2:ℂ)*Complex.I*z)
  let S := missingDisk initialNewtonProfile
  let A := fun n : ℕ => -(2/Real.pi)*
    ((∫ w in S, regularizedLogDerivative (streamSmoothingScale n) (z-w)) v)
  let B := fun n : ℕ => -(1/(2*Real.pi))*(∫ s in (0:ℝ)..Real.pi,
    ((1-s/Real.pi)*monoExpr newCoefficients (centerZ s))*
      signedRegPolarSource (streamSmoothingScale n) z (s,initialNewtonProfile s))
  have hzero : ‖(0:WeightedBanach)‖ ≤ radius := by simp [radius]
  have g := newCenter_goodProfile 0 hzero
  obtain ⟨h0,_,hp⟩ := clamped_new_center_margin (weightedBanachEquiv (0 : WeightedBanach)) (by exact hzero)
  have hsub := patch_subset_unit_ball h0 hp
  have hA : Tendsto A atTop
      (𝓝 (fderiv ℝ (polarStreamResidual initialNewtonProfile) (d,t) (1,0))) := by
    apply Metric.tendsto_nhds.2
    intro r hr
    have hf : Tendsto (fun n => Real.pi*streamSmoothingScale n) atTop (𝓝 0) := by
      simpa only [mul_zero] using streamSmoothingScale_tendsto.const_mul Real.pi
    filter_upwards [(tendsto_order.1 hf).2 r hr] with n hn
    rw [Real.dist_eq]
    exact (missing_angular_smoothing_error g.continuous hsub d t ht (streamSmoothingScale_pos n)).trans_lt hn
  have hEq : A=B := by
    funext n
    have heen := streamSmoothingScale_pos n
    have hi : IntegrableOn (fun w => regularizedLogDerivative (streamSmoothingScale n) (z-w)) S := by
      have hc : Continuous (fun w => regularizedLogDerivative (streamSmoothingScale n) (z-w)) :=
        (regularizedLogDerivative_continuous heen).comp (continuous_const.sub continuous_id)
      exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) 1)).mono_set
        (diff_subset.trans Metric.ball_subset_closedBall)
    dsimp only [A,B]
    rw [ContinuousLinearMap.integral_apply hi,initial_smoothed_missing_to_boundary heen z]
    ring
  rw [hEq] at hA
  exact tendsto_nhds_unique hA
    ((initial_signedOrbit_boundary_log_limit (t:=t) hd).const_mul (-(1/(2*Real.pi))))

#print axioms initial_angular_boundary_identity
end VortexM2
