import VortexM2.M2Tail
import VortexM2.M2MasterClosure
import VortexM2.CertifiedWoodbury
import VortexM2.PrincipalRows
import VortexM2.TargetBIntegrableAndTails

namespace VortexM2
open Set FiniteCert TracePanel M2Tail
noncomputable section

def oldMultiplierAbs : Prop :=
  ∀ d ∈ Ioc (0:ℝ) Real.pi,
    let G := clampedCandidate oldCoefficients
    |boundaryMultiplier G d (G d) / (d*endpointWeight d)| ∈ Icc (57/2500:ℝ) (2/5)

theorem m2_multiplier_at_origin :
    oldCenter_multiplierMap zeroPhase ∈ Icc (57/2500:ℝ) (2/5) := by
  change continuousNormalizedMultiplier _ 0 ∈ _
  rw [continuousNormalizedMultiplier,if_pos rfl]
  constructor
  · rw [le_div_iff₀ (by positivity : 0 < 2*Real.pi)]
    linarith [Real.pi_lt_d2]
  · rw [div_le_iff₀ (by positivity : 0 < 2*Real.pi)]
    linarith [Real.pi_gt_three]

/-- Absolute lower bounds suffice. Continuity and the explicit value at
the origin exclude a negative branch on the connected interval. -/
theorem m2_multiplier_interval (h : oldMultiplierAbs) (d : PhaseInterval) :
    oldCenter_multiplierMap d ∈ Icc (57/2500:ℝ) (2/5) := by
  let f := continuousNormalizedMultiplier (clampedCandidate oldCoefficients)
  have ha : ∀ x ∈ Icc (0:ℝ) Real.pi, |f x| ∈ Icc (57/2500:ℝ) (2/5) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with he | hp
    · rw [← he,abs_of_nonneg (show 0 ≤ f 0 from
        (by norm_num : (0:ℝ) ≤ 57/2500).trans m2_multiplier_at_origin.1)]
      exact m2_multiplier_at_origin
    · unfold f
      rw [continuousNormalizedMultiplier,if_neg hp.ne']
      exact h x ⟨hp,hx.2⟩
  have hp : 0 ≤ f d := by
    by_contra! hneg
    have hc : ContinuousOn f (Icc (0:ℝ) d.val) :=
      oldCenter_multiplier_continuous.mono (Icc_subset_Icc_right d.2.2)
    have h0 : 0 ≤ f 0 := (by norm_num : (0:ℝ) ≤ 57/2500).trans m2_multiplier_at_origin.1
    obtain ⟨x,hx,hz⟩ := intermediate_value_Icc' d.2.1 hc (show (0:ℝ) ∈ Icc (f d) (f 0)
      from ⟨hneg.le,h0⟩)
    have hn := (ha x ⟨hx.1,hx.2.trans d.2.2⟩).1
    rw [hz,abs_zero] at hn
    norm_num at hn
  have hd := ha d d.2
  rw [abs_of_nonneg hp] at hd
  exact hd

def m2T (h : oldMultiplierAbs) : Op :=
  (oldCenter_diagInv (by norm_num : (0:ℝ)<57/2500)
    (fun d => (m2_multiplier_interval h d).1)).comp oldCenter_sourceGraphOperator

theorem m2_principal_norm (h : oldMultiplierAbs) (q : Quadrature M2.mesh_ok (m2T h)) :
    ‖oldCenter_principalDerivative‖ ≤ 8/5 := by
  have hm : ‖oldCenter_multiplierMap‖ ≤ 2/5 := by
    apply (ContinuousMap.norm_le _ (by norm_num : (0:ℝ) ≤ 2/5)).mpr
    intro x
    obtain ⟨h₀,h₁⟩ := m2_multiplier_interval h x
    rw [Real.norm_eq_abs,abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 57/2500).trans h₀)]
    exact h₁
  have hd : ‖oldCenter_diagOp‖ ≤ 2/5 :=
    (weightedMultiply_norm _).trans (by rw [norm_neg]; exact hm)
  have htwo := (oldCenter_diag_factorization (by norm_num : (0:ℝ)<57/2500)
    (fun d => (m2_multiplier_interval h d).1)).2.1
  have heq : oldCenter_sourceGraphOperator = oldCenter_diagOp.comp (m2T h) := by
    rw [m2T,← ContinuousLinearMap.comp_assoc,htwo]
    rfl
  have hs : ‖oldCenter_sourceGraphOperator‖ ≤ (2:ℝ)/5*3 := by
    rw [heq]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hd q.source_norm (norm_nonneg _) (by norm_num))
  refine (norm_sub_le oldCenter_sourceGraphOperator (weightedMultiply oldCenter_multiplierMap)).trans ?_
  exact (add_le_add hs ((weightedMultiply_norm _).trans hm)).trans
    (by norm_num : (2:ℝ)/5*3 + 2/5 ≤ 8/5)

def fullTraceAt (L : ℝ) : ℝ :=
  let d := Real.pi * Real.exp (1-L)
  ((1 / (4 * Real.pi)) * (∫ s in (0:ℝ)..Real.pi,
    realFullTrace d (initialNewtonProfile d) (deriv initialNewtonProfile d) s)) /
      (d * endpointWeight d)

def RegularTraceInputs : Prop :=
  ∀ p ∈ panels, Extension unitAnnulus p.majorant (fullTraceAt ∘ param p) ∧
    Targets p.coeffs (fullTraceAt ∘ param p)

theorem m2_residual_norm (h : RegularTraceInputs) (t : M2Tail.Estimates) :
    ‖newCenter_residualExtension 0‖ ≤ residualCap := by
  apply initial_residual_bound_of_forcing_and_corner dStar_pos _ (fun _ hd => tail_le t hd)
  intro d hd
  have hp := dStar_pos.trans hd.1
  have hl : 1 < endpointWeight d := by
    have hlog := Real.log_pos ((one_lt_div hp).mpr hd.2)
    unfold endpointWeight
    linarith
  have hr : endpointWeight d ≤ 65 :=
    (weight_anti dStar_pos hd.1.le).trans_eq log_at_star
  have ht := finite_bound (f:=fullTraceAt) h (show endpointWeight d ∈ Ioc (1:ℝ) 65 from ⟨hl,hr⟩)
  have he : Real.pi * Real.exp (1-endpointWeight d) = d := by
    rw [endpointWeight,show 1-(1+Real.log (Real.pi/d)) = -Real.log (Real.pi/d) by ring,
      Real.exp_neg,Real.exp_log (div_pos Real.pi_pos hp)]
    field_simp
  dsimp only [fullTraceAt] at ht
  rw [he] at ht
  rw [initialTraceForcing_eq_full_integral ⟨hp,hd.2⟩]
  exact ht

/-- Remaining analytic obligations. No projection, inverse, inverse identities,
operator norm, or global residual bound is supplied by the caller. -/
structure M2AnalyticInputs : Prop where
  multiplier : oldMultiplierAbs
  rows : Quadrature M2.mesh_ok (m2T multiplier)
  regular : RegularTraceInputs
  tail : M2Tail.Estimates

theorem m2_continuum_of_inputs (a : M2AnalyticInputs) :
    Nonempty M2ContinuumQuadratureCertificate := by
  obtain ⟨V,hl,hr,hs,hz⟩ := M2.woodbury a.rows
  exact ⟨⟨fun d => (m2_multiplier_interval a.multiplier d).1,
    m2_principal_norm a.multiplier a.rows,m2_residual_norm a.regular a.tail,
    M2.mesh_ok.mesh.P,V,hl,hr,hs,hz⟩⟩

theorem m2_right_angle_of_inputs (a : M2AnalyticInputs) :
    ∃ x ∈ newCenter_domain, CertifiedTwoCornerGeometry
      (trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)) := by
  obtain ⟨cert⟩ := m2_continuum_of_inputs a
  exact m2_right_angle_vortex_patch_exists cert

#print axioms m2_multiplier_interval
#print axioms m2_principal_norm
#print axioms m2_residual_norm
#print axioms m2_continuum_of_inputs
#print axioms m2_right_angle_of_inputs
end
end VortexM2
