import VortexM2.ContinuousSubgraph

open MeasureTheory Set
namespace VortexM2

noncomputable def regOrbitDensity (ε : ℝ) (z : ℂ) (s y : ℝ) : ℝ :=
  regAngularDensity ε z s y + regAngularDensity ε z (s+2*Real.pi) y +
    regAngularDensity ε z (-s) y + regAngularDensity ε z (2*Real.pi-s) y

theorem signedRegPolarSource_angular {ε : ℝ} (he : 0<ε) (z : ℂ) (s y : ℝ) :
    fderiv ℝ (signedRegPolarSource ε z) (s,y) (1,0) = -regOrbitDensity ε z s y := by
  have h := ((signedRegPolarSource_contDiff he z).differentiable (by norm_num) (s,y)).hasFDerivAt
  have hline := HasFDerivAt.comp_hasDerivAt s h
    ((hasDerivAt_id s).prodMk (hasDerivAt_const (x:=s) y))
  change HasDerivAt (fun x => signedRegPolarSource ε z (x,y)) _ s at hline
  exact hline.unique (signedRegPolarSource_hasAngularDeriv he z s y)

theorem initial_regularized_four_sector_ibp {ε : ℝ} (he : 0<ε) (z : ℂ) :
    (∫ s in (0:ℝ)..Real.pi, ∫ y in (0:ℝ)..initialNewtonProfile s,
      regOrbitDensity ε z s y) =
    ∫ s in (0:ℝ)..Real.pi,
      ((1-s/Real.pi)*monoExpr newCoefficients (centerZ s))*
        signedRegPolarSource ε z (s,initialNewtonProfile s) := by
  let F := signedRegPolarSource ε z
  let U := fun s => ∫ y in (0:ℝ)..initialNewtonProfile s, F (s,y)
  let I := fun s => ∫ y in (0:ℝ)..initialNewtonProfile s, fderiv ℝ F (s,y) (1,0)
  let E := fun s => (1-s/Real.pi)*monoExpr newCoefficients (centerZ s)
  let J := fun s => E s*F (s,initialNewtonProfile s)
  have hF := signedRegPolarSource_contDiff he z
  have hzero : ‖(0:WeightedBanach)‖ ≤ radius := by simp [radius]
  have hG := (newCenter_goodProfile 0 hzero).continuous
  have hU := continuous_subgraph_integral hG hF.continuous
  have hI : Continuous I := continuous_subgraph_integral hG
    ((hF.continuous_fderiv_apply (by norm_num)).comp (continuous_id.prodMk continuous_const))
  have hJ : ContinuousOn J (Icc (0:ℝ) Real.pi) :=
    initial_profile_derivExt_continuousOn.mul
      ((hF.continuous.comp (continuous_id.prodMk hG)).continuousOn)
  have hd (s : ℝ) (hs : s∈Ioo (0:ℝ) Real.pi) : HasDerivAt U (I s+J s) s := by
    have hh := initial_subgraph_upperLimit_hasDeriv hF hs
    simpa only [U,I,J,E,initial_profile_deriv_eq_mono hs] using hh
  have hends : U Real.pi=U 0 := by simp [U,F]
  have h := periodicSubgraphFTC Real.pi_pos.le hU.continuousOn hd
    (hI.intervalIntegrable _ _) (hJ.intervalIntegrable_of_Icc Real.pi_pos.le) hends
  simp only [I,F,signedRegPolarSource_angular he,intervalIntegral.integral_neg] at h
  exact neg_injective h

#print axioms initial_regularized_four_sector_ibp
end VortexM2
