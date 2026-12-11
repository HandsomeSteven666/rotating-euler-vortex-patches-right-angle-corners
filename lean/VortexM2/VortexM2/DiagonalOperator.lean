import VortexM2.SourceOperator
open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2

noncomputable def weightedMultiply (f : C(PhaseInterval,ℝ)) : WeightedBanach →L[ℝ] WeightedBanach := by
  let T : WeightedBanach →ₗ[ℝ] WeightedBanach :=
    { toFun := fun h => ⟨f*h.1, by
        have hz : h.1 zeroPhase=0 := h.2
        change f zeroPhase*h.1 zeroPhase = 0
        simp [hz]⟩
      map_add' := fun x y => by
        apply Subtype.ext
        ext d
        change f d*(x.1 d+y.1 d)=f d*x.1 d+f d*y.1 d
        ring
      map_smul' := fun u x => by
        apply Subtype.ext
        ext d
        change f d*(u*x.1 d)=u*(f d*x.1 d)
        ring }
  apply T.mkContinuous ‖f‖
  intro x
  change ‖f*x.1‖≤‖f‖*‖x.1‖
  exact norm_mul_le _ _

theorem weightedMultiply_apply (f : C(PhaseInterval,ℝ)) (x : WeightedBanach) (d : PhaseInterval) :
    (weightedMultiply f x).1 d=f d*x.1 d := rfl

theorem weightedMultiply_norm (f : C(PhaseInterval,ℝ)) : ‖weightedMultiply f‖≤‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖f*x.1‖≤‖f‖*‖x.1‖
  exact norm_mul_le _ _

noncomputable def newCenter_multiplierMap (x : WeightedBanach) (hx : ‖x‖≤radius) :
    C(PhaseInterval,ℝ) :=
  ⟨fun d => continuousNormalizedMultiplier (trialProfile (clampedCandidate newCoefficients)
    (weightedBanachEquiv x)) d, (newCenter_multiplier_continuous x hx).restrict⟩

noncomputable def newCenter_principalDerivative (x : WeightedBanach) (hx : ‖x‖≤radius) :
    WeightedBanach →L[ℝ] WeightedBanach :=
  newCenter_sourceGraphOperator x hx - weightedMultiply (newCenter_multiplierMap x hx)

theorem newCenter_principalDerivative_apply (x : WeightedBanach) (hx : ‖x‖≤radius)
    (h : WeightedBanach) (d : PhaseInterval) :
    let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
    (newCenter_principalDerivative x hx h).1 d =
      continuousSourceRow G (sourceDirection h) d-continuousNormalizedMultiplier G d*h.1 d := by
  dsimp only
  change (newCenter_sourceGraphOperator x hx h).1 d-(weightedMultiply (newCenter_multiplierMap x hx) h).1 d = _
  rw [newCenter_sourceGraphOperator_apply,weightedMultiply_apply]
  rfl

theorem newCenter_directional_principal_plus_residual (x h : WeightedBanach) (d : PhaseInterval)
    (hd : 0<(d:ℝ)) (hx : ‖x‖≤radius) :
    HasDerivAt (fun q : ℝ => normalizedResidual (clampedCandidate newCoefficients)
      (weightedBanachEquiv (x+q • h)) d)
      ((newCenter_principalDerivative x hx h).1 d -
        (d:ℝ)*normalizedResidual (clampedCandidate newCoefficients) (weightedBanachEquiv x) d*h.1 d) 0 := by
  let xg := weightedBanachEquiv x
  let G := trialProfile (clampedCandidate newCoefficients) xg
  let H := sourceDirection h
  have hx' : ‖xg.1‖≤1/200000000 := hx
  have hpositive := (clamped_new_center_margin xg hx').2.2
  have hG : Measurable G := ((clampedCandidate_continuous newCoefficients).add
    (extendedPerturbation_continuous xg)).measurable
  have hH : Measurable H :=
    (extendedPerturbation_continuous (weightedBanachEquiv h)).measurable
  have hcone (s : ℝ) (hs : s∈Ioc 0 Real.pi) : G s≤5*s := by
    have hU := newCenter_upper_cone hs.1 hs.2
    have hX := (extendedPerturbation_abs_le xg hs.1.le).trans
      (mul_le_mul_of_nonneg_right hx' hs.1.le)
    change clampedCandidate newCoefficients s+extendedPerturbation xg s≤5*s
    linarith [le_abs_self (extendedPerturbation xg s),hs.1]
  have hsplit := normalized_joint_split (Y:=5*Real.pi) (L:=‖h‖) (κ:=5)
    (v:=h.1 d) hG hH d.2 hd (hpositive d hd d.2.2) (by positivity) (norm_nonneg _)
    (fun s hs => (hpositive s hs.1 hs.2).le)
    (fun s hs => (hcone s hs).trans (mul_le_mul_of_nonneg_left hs.2 (by norm_num)))
    hcone (fun s hs => extendedPerturbation_abs_le (weightedBanachEquiv h) hs.1.le)
  have hh : extendedPerturbation (weightedBanachEquiv h) d=(d:ℝ)*h.1 d := by
    rw [extended_matches]
    rfl
  have hj := normalized_directional_newCenter x h d hd hx
  dsimp only at hj
  rw [hh] at hj
  change HasDerivAt _ (((1/(4*Real.pi))*(∫ s in (0:ℝ)..Real.pi,
    heightDerivativeNumerator d s (G s) (G d)*((d:ℝ)*h.1 d)+
      H s*(Real.exp (-(G s))*kernelCorrected d (G d) s (G s))))/((d:ℝ)^2*endpointWeight d)) 0 at hj
  rw [hsplit] at hj
  rw [newCenter_principalDerivative_apply]
  simp only [continuousSourceRow,continuousNormalizedMultiplier,if_neg hd.ne']
  unfold normalizedResidual
  change HasDerivAt _ (sourceDerivativeRow G H d (G d)-
    boundaryMultiplier G d (G d)/((d:ℝ)*endpointWeight d)*h.1 d-
    (d:ℝ)*(unnormalizedResidual G d (G d)/((d:ℝ)^2*endpointWeight d))*h.1 d) 0
  convert hj using 2
  ring

#print axioms weightedMultiply_norm
#print axioms newCenter_principalDerivative_apply
#print axioms newCenter_directional_principal_plus_residual
end VortexM2
