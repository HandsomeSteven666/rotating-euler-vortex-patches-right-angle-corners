import VortexM2.BoundaryOperatorModulus
import VortexM2.GraphFrechetBridge
import VortexM2.QuantitativeDerivativeModulus

open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2

/-! # Step 2.4: Full Off-Solution Derivative Modulus (`thm:moduli`(ii) & `hMod` Elimination)

Constructs the canonical Fréchet derivative `oldCenter_derivative` at `oldCenter`
(`clampedCandidate oldCoefficients`), proves the ODE residual-difference bound along the
recentering + Newton segment `τ ↦ oldCenter + τ • (oldCenter_shift + x)` via
`linear_ode_unit_bound`, and discharges `hMod` completely under `‖oldCenter_derivative‖ ≤ 20`.
-/

/-- The recentering shift `newCenter - oldCenter` as an element of `WeightedBanach`. -/
noncomputable def oldCenter_shift : WeightedBanach :=
  weightedBanachEquiv.symm recenteringGraph

theorem oldCenter_shift_norm_le : ‖oldCenter_shift‖ ≤ 1 / 625000000 := by
  have h1 : ‖oldCenter_shift‖ = ‖recenteringGraph.1‖ := by
    change ‖(weightedBanachEquiv.symm recenteringGraph).1‖ = ‖recenteringGraph.1‖
    rfl
  rw [h1]
  exact recenter_shift_norm_bound_short

theorem newCenter_trialProfile_eq_oldCenter_shift (x : WeightedBanach)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) Real.pi) :
    trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x) s =
      trialProfile (clampedCandidate oldCoefficients) (weightedBanachEquiv (oldCenter_shift + x)) s := by
  let d : PhaseInterval := ⟨s, hs⟩
  have hnew : clampedCandidate newCoefficients s = newCenter d :=
    clampedCandidate_matches newCoefficients d
  have hold : clampedCandidate oldCoefficients s = oldCenter d :=
    clampedCandidate_matches oldCoefficients d
  have hshift := new_center_exact_shift_short d
  have hclamp : clampPhase s = d := by
    apply Subtype.ext
    change max 0 (min Real.pi s) = s
    rw [min_eq_right hs.2, max_eq_right hs.1]
  change clampedCandidate newCoefficients s + s * x.1 (clampPhase s) =
    clampedCandidate oldCoefficients s + s * (oldCenter_shift + x).1 (clampPhase s)
  rw [hnew, hold, hshift, hclamp]
  have hp : perturbation recenteringGraph d = s * oldCenter_shift.1 d := rfl
  rw [hp]
  change oldCenter d + s * oldCenter_shift.1 d + s * x.1 d =
    oldCenter d + s * (oldCenter_shift.1 d + x.1 d)
  ring

theorem oldCenter_endpoint_limit :
    Tendsto (fun d : ℝ => clampedCandidate oldCoefficients d / d) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hder := clampedCandidate_right_derivative oldCoefficients
  rw [hasDerivWithinAt_iff_tendsto_slope] at hder
  have he : Ici (0 : ℝ) \ {0} = Ioi 0 := by
    ext d
    simp only [mem_diff, mem_Ici, mem_singleton_iff, mem_Ioi]
    exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2), fun h => ⟨h.le, h.ne'⟩⟩
  rw [he] at hder
  apply hder.congr'
  exact Eventually.of_forall fun d => by
    rw [slope_def_field, clampedCandidate_at_zero, sub_zero, sub_zero]

theorem oldCenter_multiplier_continuous :
    ContinuousOn (continuousNormalizedMultiplier (clampedCandidate oldCoefficients)) (Icc 0 Real.pi) := by
  have hm : Measurable (clampedCandidate oldCoefficients) :=
    (clampedCandidate_continuous oldCoefficients).measurable
  have hc : Continuous (clampedCandidate oldCoefficients) :=
    clampedCandidate_continuous oldCoefficients
  exact continuousNormalizedMultiplier_continuousOn hm hc.continuousOn (Y := 16 / 5)
    (fun s hs => (oldCenter_wide_cone hs).1)
    (fun s hs => (oldCenter_wide_cone hs).2.2)
    (fun s hs => (oldCenter_wide_cone hs).2.1.trans (by linarith [hs.1]))
    oldCenter_endpoint_limit

noncomputable def oldCenter_multiplierMap : C(PhaseInterval, ℝ) :=
  ⟨fun d => continuousNormalizedMultiplier (clampedCandidate oldCoefficients) d,
    oldCenter_multiplier_continuous.restrict⟩

noncomputable def oldCenter_sourceGraphOperator : WeightedBanach →L[ℝ] WeightedBanach :=
  sourceGraphOperator (Y := 16 / 5)
    (clampedCandidate_continuous oldCoefficients).measurable
    (clampedCandidate_continuous oldCoefficients).continuousOn
    (fun s hs => (oldCenter_wide_cone hs).1)
    (fun s hs => (oldCenter_wide_cone hs).2.2)
    (fun s hs => (oldCenter_wide_cone hs).2.1.trans (by linarith [hs.1]))
    oldCenter_endpoint_limit

theorem oldCenter_sourceGraphOperator_apply (h : WeightedBanach) (d : PhaseInterval) :
    (oldCenter_sourceGraphOperator h).1 d =
      continuousSourceRow (clampedCandidate oldCoefficients) (sourceDirection h) d :=
  sourceGraphOperator_apply _ _ _ _ _ _ h d

noncomputable def oldCenter_principalDerivative : WeightedBanach →L[ℝ] WeightedBanach :=
  oldCenter_sourceGraphOperator - weightedMultiply oldCenter_multiplierMap

theorem oldCenter_principalDerivative_apply (h : WeightedBanach) (d : PhaseInterval) :
    (oldCenter_principalDerivative h).1 d =
      continuousSourceRow (clampedCandidate oldCoefficients) (sourceDirection h) d -
      continuousNormalizedMultiplier (clampedCandidate oldCoefficients) d * h.1 d := by
  change (oldCenter_sourceGraphOperator h).1 d - (weightedMultiply oldCenter_multiplierMap h).1 d = _
  rw [oldCenter_sourceGraphOperator_apply, weightedMultiply_apply]
  rfl

theorem oldCenter_residual_continuous :
    ContinuousOn (continuousResidual (clampedCandidate oldCoefficients)) (Icc 0 Real.pi) :=
  continuousResidual_continuousOn (Y := 16 / 5)
    (clampedCandidate_continuous oldCoefficients).measurable
    (by norm_num)
    (clampedCandidate_continuous oldCoefficients).continuousOn
    (fun s hs => (oldCenter_wide_cone hs).1)
    (fun s hs => (oldCenter_wide_cone hs).2.2)
    (fun s hs => (oldCenter_wide_cone hs).2.1.trans (by linarith [hs.1]))
    oldCenter_endpoint_limit

noncomputable def oldCenter_residualGraph : WeightedBanach :=
  ⟨⟨fun d => continuousResidual (clampedCandidate oldCoefficients) d,
    oldCenter_residual_continuous.restrict⟩,
   by simp [weightedSubspace, zeroPhase, continuousResidual]⟩

theorem oldCenter_residualGraph_apply (d : PhaseInterval) (hd : 0 < (d : ℝ)) :
    oldCenter_residualGraph.1 d =
      unnormalizedResidual (clampedCandidate oldCoefficients) d (clampedCandidate oldCoefficients d) /
        ((d : ℝ) ^ 2 * endpointWeight d) := by
  simp [oldCenter_residualGraph, continuousResidual, hd.ne']

noncomputable def oldCenter_residualCorrectionMap : C(PhaseInterval, ℝ) :=
  ⟨fun d => (d : ℝ) * oldCenter_residualGraph.1 d,
    continuous_subtype_val.mul oldCenter_residualGraph.1.continuous⟩

noncomputable def oldCenter_derivative : WeightedBanach →L[ℝ] WeightedBanach :=
  oldCenter_principalDerivative - weightedMultiply oldCenter_residualCorrectionMap

/-- Directional derivative along the ray `τ ↦ oldCenter + τ • v` for any `‖v‖ ≤ oldCenterTotalRadius`. -/
theorem oldCenter_ray_hasDerivAt {v : WeightedBanach} (hv : ‖v‖ ≤ oldCenterTotalRadius)
    (d : PhaseInterval) (hd : 0 < (d : ℝ)) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    let Gτ := trialProfile (clampedCandidate oldCoefficients) (weightedBanachEquiv (τ • v))
    HasDerivAt
      (fun q : ℝ => normalizedResidual (clampedCandidate oldCoefficients) (weightedBanachEquiv (q • v)) d)
      ((continuousSourceRow Gτ (sourceDirection v) d - continuousNormalizedMultiplier Gτ d * v.1 d) -
        (d : ℝ) * normalizedResidual (clampedCandidate oldCoefficients) (weightedBanachEquiv (τ • v)) d * v.1 d)
      τ := by
  dsimp only
  let Gτ := trialProfile (clampedCandidate oldCoefficients) (weightedBanachEquiv (τ • v))
  let H := sourceDirection v
  let L : ℝ := ‖v‖
  let ε : ℝ := 1 / (8 * (L + 1))
  have hL0 : 0 ≤ L := norm_nonneg v
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hSig_le : oldCenterTotalRadius ≤ 1 / 8 := by norm_num [oldCenterTotalRadius]
  have hGτ : Measurable Gτ :=
    ((clampedCandidate_continuous oldCoefficients).add
      (extendedPerturbation_continuous (weightedBanachEquiv (τ • v)))).measurable
  have hH : Measurable H := (extendedPerturbation_continuous (weightedBanachEquiv v)).measurable
  have hτv_norm : ‖(weightedBanachEquiv (τ • v)).1‖ ≤ oldCenterTotalRadius := by
    have h1 : ‖(weightedBanachEquiv (τ • v)).1‖ = ‖τ • v‖ := rfl
    rw [h1]
    refine (norm_smul_le τ v).trans ?_
    rw [Real.norm_eq_abs, abs_of_nonneg hτ.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) hτ.2).trans hv
  have hGτ_bounds : ∀ s ∈ Ioc (0 : ℝ) Real.pi, 0 < Gτ s ∧ Gτ s ≤ 5 * s := by
    intro s hs
    have hlow : s / 2 ≤ clampedCandidate oldCoefficients s := by
      let u : PhaseInterval := ⟨s, hs.1.le, hs.2⟩
      exact (oldCenter_lower_cone u).trans_eq (clampedCandidate_matches oldCoefficients u).symm
    have hhi := (oldCenter_wide_cone hs).2.1
    have hpert : |extendedPerturbation (weightedBanachEquiv (τ • v)) s| ≤ (1 / 8 : ℝ) * s :=
      (extendedPerturbation_abs_le _ hs.1.le).trans
        (mul_le_mul_of_nonneg_right (hτv_norm.trans hSig_le) hs.1.le)
    dsimp only [Gτ, trialProfile]
    exact ⟨by linarith [(abs_le.mp hpert).1, hs.1], by linarith [(abs_le.mp hpert).2, hs.1]⟩
  have hP : ∀ q ∈ Metric.ball (0 : ℝ) ε, ∀ s ∈ Ioc (0 : ℝ) Real.pi,
      0 ≤ Gτ s + q * H s ∧ Gτ s + q * H s ≤ 5 * Real.pi ∧ Gτ s + q * H s ≤ 5 * s := by
    intro q hq s hs
    have hδ : |q| * L ≤ 1 / 8 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hq
      have hεL : ε * (L + 1) = 1 / 8 := by dsimp [ε]; field_simp; ring
      have hm := mul_le_mul_of_nonneg_right hq.le (by positivity : 0 ≤ L + 1)
      nlinarith [abs_nonneg q]
    have hh : |q * H s| ≤ s / 8 := by
      rw [abs_mul]
      have hHs : |H s| ≤ L * s := extendedPerturbation_abs_le (weightedBanachEquiv v) hs.1.le
      have h1 := mul_le_mul_of_nonneg_left hHs (abs_nonneg q)
      have h2 : |q| * (L * s) = (|q| * L) * s := by ring
      have h3 : (|q| * L) * s ≤ (1 / 8 : ℝ) * s := mul_le_mul_of_nonneg_right hδ hs.1.le
      linarith
    have hlow : s / 2 ≤ clampedCandidate oldCoefficients s := by
      let u : PhaseInterval := ⟨s, hs.1.le, hs.2⟩
      exact (oldCenter_lower_cone u).trans_eq (clampedCandidate_matches oldCoefficients u).symm
    have hhi := (oldCenter_wide_cone hs).2.1
    have hpert : |extendedPerturbation (weightedBanachEquiv (τ • v)) s| ≤ (1 / 8 : ℝ) * s :=
      (extendedPerturbation_abs_le _ hs.1.le).trans
        (mul_le_mul_of_nonneg_right (hτv_norm.trans hSig_le) hs.1.le)
    have hlo : 0 ≤ Gτ s + q * H s := by
      dsimp only [Gτ, trialProfile]; linarith [(abs_le.mp hpert).1, (abs_le.mp hh).1, hs.1]
    have hup : Gτ s + q * H s ≤ 5 * s := by
      dsimp only [Gτ, trialProfile]; linarith [(abs_le.mp hpert).2, (abs_le.mp hh).2, hs.1]
    exact ⟨hlo, hup.trans (mul_le_mul_of_nonneg_left hs.2 (by norm_num)), hup⟩
  have hMain := unnormalizedResidual_joint_directional (T := 5 * Real.pi) (Y := 5 * Real.pi)
    (κ := 5) (L := L) (ε := ε) (a := H d) (t := Gτ d)
    hGτ hH d.2 (by positivity) (by positivity) (by norm_num) hL0 hε
    (fun q hq => by
      have hh := hP q hq d ⟨hd, d.2.2⟩
      exact ⟨hh.1, by rw [abs_of_nonneg hh.1]; exact hh.2.1⟩)
    (fun s hs => extendedPerturbation_abs_le (weightedBanachEquiv v) hs.1.le) hP
  have hdir := hMain.div_const ((d : ℝ) ^ 2 * endpointWeight d)
  have hsplit := normalized_joint_split (Y := 5 * Real.pi) (L := L) (κ := 5) (v := v.1 d)
    hGτ hH d.2 hd (hGτ_bounds d ⟨hd, d.2.2⟩).1 (by positivity) hL0
    (fun s hs => (hGτ_bounds s hs).1.le)
    (fun s hs => (hGτ_bounds s hs).2.trans (mul_le_mul_of_nonneg_left hs.2 (by norm_num)))
    (fun s hs => (hGτ_bounds s hs).2)
    (fun s hs => extendedPerturbation_abs_le (weightedBanachEquiv v) hs.1.le)
  have hHd : H d = (d : ℝ) * v.1 d := by
    change extendedPerturbation (weightedBanachEquiv v) d = (d : ℝ) * v.1 d
    rw [extended_matches]; rfl
  rw [hHd] at hdir
  rw [hsplit] at hdir
  -- Shift derivative from q = 0 to q = τ via q ↦ q - τ
  have hdir' : HasDerivAt
      (fun x => unnormalizedResidual (fun s => Gτ s + x * H s) d (Gτ d + x * ((d : ℝ) * v.1 d)) /
        ((d : ℝ) ^ 2 * endpointWeight d))
      (-(boundaryMultiplier Gτ d (Gτ d) / ((d : ℝ) * endpointWeight d)) * v.1 d +
        sourceDerivativeRow Gτ H d (Gτ d) -
        (d : ℝ) * (unnormalizedResidual Gτ d (Gτ d) / ((d : ℝ) ^ 2 * endpointWeight d)) * v.1 d)
      ((fun q : ℝ => q - τ) τ) := by
    simpa only [sub_self] using hdir
  have hshift := hdir'.comp (h := fun q : ℝ => q - τ) τ ((hasDerivAt_id τ).sub_const τ)
  simp only [mul_one] at hshift
  have heq : (fun q : ℝ => normalizedResidual (clampedCandidate oldCoefficients) (weightedBanachEquiv (q • v)) d) =
      (fun q : ℝ => unnormalizedResidual (fun s => Gτ s + (q - τ) * H s) d (Gτ d + (q - τ) * ((d : ℝ) * v.1 d)) /
        ((d : ℝ) ^ 2 * endpointWeight d)) := by
    funext q
    unfold normalizedResidual
    have hfun : trialProfile (clampedCandidate oldCoefficients) (weightedBanachEquiv (q • v)) =
        fun s => Gτ s + (q - τ) * H s := by
      funext s
      change clampedCandidate oldCoefficients s + s * (q * v.1 (clampPhase s)) =
        (clampedCandidate oldCoefficients s + s * (τ * v.1 (clampPhase s))) + (q - τ) * (s * v.1 (clampPhase s))
      ring
    rw [hfun, ← hHd]
  rw [heq]
  convert hshift using 1
  simp only [continuousSourceRow, continuousNormalizedMultiplier, if_neg hd.ne']
  unfold normalizedResidual
  ring

/-- Off-solution residual-difference bound along `oldCenter` → `newCenter + x`:
for `x ∈ newCenter_domain` and `‖oldCenter_derivative‖ ≤ 20`,
`‖newCenter_residualGraph x hx - oldCenter_residualGraph‖ ≤
  exp(π Σ) * Σ * (‖oldCenter_derivative‖ + 650 Σ (1 - log Σ))`. -/
theorem m2_residual_diff_ode_bound {x : WeightedBanach} (hx : x ∈ newCenter_domain) :
    ‖newCenter_residualGraph x hx - oldCenter_residualGraph‖ ≤
      Real.exp (Real.pi * oldCenterTotalRadius) * oldCenterTotalRadius *
        (‖oldCenter_derivative‖ + 650 * oldCenterTotalRadius * (1 - Real.log oldCenterTotalRadius)) := by
  let v : WeightedBanach := oldCenter_shift + x
  have hv : ‖v‖ ≤ oldCenterTotalRadius := by
    have h1 := norm_add_le oldCenter_shift x
    have h2 := oldCenter_shift_norm_le
    have h3 : ‖x‖ ≤ radius := hx
    linarith [m2_recenter_total_radius_eq]
  have hSig0 : 0 < oldCenterTotalRadius := m2_total_radius_in_modulus_range.1
  have hSig1 : oldCenterTotalRadius ≤ 1 / 100 := m2_total_radius_in_modulus_range.2
  have hlog_ge1 : 1 ≤ 1 - Real.log oldCenterTotalRadius := by
    have : Real.log oldCenterTotalRadius ≤ 0 := Real.log_nonpos hSig0.le (by linarith)
    linarith
  let M : ℝ := oldCenterTotalRadius *
    (‖oldCenter_derivative‖ + 650 * oldCenterTotalRadius * (1 - Real.log oldCenterTotalRadius))
  have hM_nn : 0 ≤ M := by
    dsimp only [M]; positivity
  change ‖(newCenter_residualGraph x hx - oldCenter_residualGraph).1‖ ≤ _
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro d
  by_cases hd0 : (d : ℝ) = 0
  · have hdz : d = zeroPhase := Subtype.ext hd0
    subst hdz
    have h0 : (newCenter_residualGraph x hx - oldCenter_residualGraph).1 zeroPhase = 0 :=
      (newCenter_residualGraph x hx - oldCenter_residualGraph).2
    rw [h0, norm_zero]; positivity
  · have hd : 0 < (d : ℝ) := lt_of_le_of_ne d.2.1 (Ne.symm hd0)
    let f : ℝ → ℝ := fun τ =>
      normalizedResidual (clampedCandidate oldCoefficients) (weightedBanachEquiv (τ • v)) d -
      normalizedResidual (clampedCandidate oldCoefficients) (weightedBanachEquiv 0) d
    let g : ℝ → ℝ := fun τ =>
      let Gτ := trialProfile (clampedCandidate oldCoefficients) (weightedBanachEquiv (τ • v))
      (continuousSourceRow Gτ (sourceDirection v) d - continuousNormalizedMultiplier Gτ d * v.1 d) -
      (d : ℝ) * normalizedResidual (clampedCandidate oldCoefficients) (weightedBanachEquiv 0) d * v.1 d
    let w : ℝ := (d : ℝ) * v.1 d
    have hf_deriv : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt f (g τ - w * f τ) τ := by
      intro τ hτ
      have hray := (oldCenter_ray_hasDerivAt hv d hd hτ).sub_const
        (normalizedResidual (clampedCandidate oldCoefficients) (weightedBanachEquiv 0) d)
      convert hray using 1
      dsimp only [f, g, w]; ring
    have hf_cont : ContinuousOn f (Icc 0 1) := fun τ hτ =>
      (hf_deriv τ hτ).continuousAt.continuousWithinAt
    have hf0 : f 0 = 0 := by simp [f]
    have hg_bound : ∀ τ ∈ Ioo (0 : ℝ) 1, |g τ| ≤ M := by
      intro τ hτ
      let Gτ := trialProfile (clampedCandidate oldCoefficients) (weightedBanachEquiv (τ • v))
      let G₀ := clampedCandidate oldCoefficients
      have hG₀ : Measurable G₀ := (clampedCandidate_continuous oldCoefficients).measurable
      have hGτ : Measurable Gτ :=
        ((clampedCandidate_continuous oldCoefficients).add
          (extendedPerturbation_continuous (weightedBanachEquiv (τ • v)))).measurable
      have hτv_norm : ‖(weightedBanachEquiv (τ • v)).1‖ ≤ oldCenterTotalRadius := by
        have h1 : ‖(weightedBanachEquiv (τ • v)).1‖ = ‖τ • v‖ := rfl
        rw [h1]
        refine (norm_smul_le τ v).trans ?_
        rw [Real.norm_eq_abs, abs_of_nonneg hτ.1.le]
        exact (mul_le_of_le_one_left (norm_nonneg v) hτ.2.le).trans hv
      have hdiff_τ : ∀ s ∈ Ioc (0 : ℝ) Real.pi, |Gτ s - G₀ s| ≤ oldCenterTotalRadius * s := by
        intro s hs
        have heq : Gτ s - G₀ s = extendedPerturbation (weightedBanachEquiv (τ • v)) s := by
          dsimp only [Gτ, G₀, trialProfile]; ring
        rw [heq]
        exact (extendedPerturbation_abs_le _ hs.1.le).trans
          (mul_le_mul_of_nonneg_right hτv_norm hs.1.le)
      have h1_nn : ∀ s ∈ Ioc (0 : ℝ) Real.pi, 0 ≤ Gτ s := by
        intro s hs
        have hlow : s / 2 ≤ G₀ s := by
          let u : PhaseInterval := ⟨s, hs.1.le, hs.2⟩
          exact (oldCenter_lower_cone u).trans_eq (clampedCandidate_matches oldCoefficients u).symm
        have hd' := (abs_le.mp (hdiff_τ s hs)).1
        have hSig_half : oldCenterTotalRadius ≤ 1 / 2 := by linarith
        nlinarith [hs.1]
      have hprinc := wide_cone_principal_pointwise_le hG₀ hGτ hSig0 hSig1
        (fun s hs => (oldCenter_wide_cone hs).1)
        (fun s hs => (oldCenter_wide_cone hs).2.1)
        (fun s hs => (oldCenter_wide_cone hs).2.2)
        h1_nn hdiff_τ v d
      have hD0v : |(oldCenter_derivative v).1 d| ≤ ‖oldCenter_derivative‖ * ‖v‖ := by
        have h1 : |(oldCenter_derivative v).1 d| ≤ ‖oldCenter_derivative v‖ := by
          simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (oldCenter_derivative v).1 d
        exact h1.trans (oldCenter_derivative.le_opNorm v)
      have hD0_eq : (oldCenter_derivative v).1 d =
          (continuousSourceRow G₀ (sourceDirection v) d - continuousNormalizedMultiplier G₀ d * v.1 d) -
          (d : ℝ) * normalizedResidual (clampedCandidate oldCoefficients) (weightedBanachEquiv 0) d * v.1 d := by
        change (oldCenter_principalDerivative v).1 d - (weightedMultiply oldCenter_residualCorrectionMap v).1 d = _
        rw [oldCenter_principalDerivative_apply, weightedMultiply_apply]
        change _ - ((d : ℝ) * oldCenter_residualGraph.1 d) * v.1 d = _
        rw [oldCenter_residualGraph_apply d hd]
        unfold normalizedResidual
        have htr0 : trialProfile (clampedCandidate oldCoefficients) (weightedBanachEquiv 0) = G₀ := by
          funext s
          change clampedCandidate oldCoefficients s + s * (0 : WeightedBanach).1 (clampPhase s) =
            clampedCandidate oldCoefficients s
          simp
        rw [htr0]
      have hg_split : g τ =
          ((continuousSourceRow Gτ (sourceDirection v) d - continuousNormalizedMultiplier Gτ d * v.1 d) -
           (continuousSourceRow G₀ (sourceDirection v) d - continuousNormalizedMultiplier G₀ d * v.1 d)) +
          (oldCenter_derivative v).1 d := by
        rw [hD0_eq]; dsimp only [g, Gτ, G₀]; ring
      rw [hg_split]
      have htri := abs_add_le
        ((continuousSourceRow Gτ (sourceDirection v) d - continuousNormalizedMultiplier Gτ d * v.1 d) -
         (continuousSourceRow G₀ (sourceDirection v) d - continuousNormalizedMultiplier G₀ d * v.1 d))
        ((oldCenter_derivative v).1 d)
      have hcomb : 650 * oldCenterTotalRadius * (1 - Real.log oldCenterTotalRadius) * ‖v‖ +
          ‖oldCenter_derivative‖ * ‖v‖ ≤ M := by
        have heq : 650 * oldCenterTotalRadius * (1 - Real.log oldCenterTotalRadius) * ‖v‖ +
            ‖oldCenter_derivative‖ * ‖v‖ =
            ‖v‖ * (‖oldCenter_derivative‖ + 650 * oldCenterTotalRadius * (1 - Real.log oldCenterTotalRadius)) := by
          ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right hv (by positivity)
      linarith only [htri, hprinc, hD0v, hcomb]
    have hode := linear_ode_unit_bound hf_cont (fun τ hτ => hf_deriv τ ⟨hτ.1.le, hτ.2.le⟩) hf0 hg_bound
    have hw_bound : |w| ≤ Real.pi * oldCenterTotalRadius := by
      dsimp only [w]
      rw [abs_mul, abs_of_pos hd]
      have hv_d : |v.1 d| ≤ ‖v‖ := by
        simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm v.1 d
      exact mul_le_mul d.2.2 (hv_d.trans hv) (abs_nonneg _) Real.pi_pos.le
    have hexp : Real.exp |w| ≤ Real.exp (Real.pi * oldCenterTotalRadius) :=
      Real.exp_le_exp.mpr hw_bound
    have hf1 : f 1 = (newCenter_residualGraph x hx - oldCenter_residualGraph).1 d := by
      change normalizedResidual (clampedCandidate oldCoefficients) (weightedBanachEquiv ((1 : ℝ) • v)) d -
        normalizedResidual (clampedCandidate oldCoefficients) (weightedBanachEquiv 0) d =
        (newCenter_residualGraph x hx).1 d - oldCenter_residualGraph.1 d
      rw [one_smul, newCenter_residualGraph_apply x hx d hd, oldCenter_residualGraph_apply d hd]
      congr 1
      · unfold normalizedResidual
        dsimp only
        have htr : trialProfile (clampedCandidate oldCoefficients) (weightedBanachEquiv v) d =
            trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x) d :=
          (newCenter_trialProfile_eq_oldCenter_shift x d.2).symm
        rw [htr]
        congr 1
        unfold unnormalizedResidual
        congr 1
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le Real.pi_pos.le] at hs
        rw [newCenter_trialProfile_eq_oldCenter_shift x hs]
      · unfold normalizedResidual
        have htr0 : trialProfile (clampedCandidate oldCoefficients) (weightedBanachEquiv 0) =
            clampedCandidate oldCoefficients := by
          funext s
          change clampedCandidate oldCoefficients s + s * (0 : WeightedBanach).1 (clampPhase s) =
            clampedCandidate oldCoefficients s
          simp
        rw [htr0]
    rw [Real.norm_eq_abs, ← hf1]
    exact (hode.trans (mul_le_mul_of_nonneg_right hexp hM_nn)).trans_eq (by dsimp only [M]; ring)

/-- Complete `m = 2` derivative modulus (`hMod` discharged completely!):
under `‖oldCenter_derivative‖ ≤ 20`, every `x ∈ newCenter_domain` satisfies
`‖newCenter_derivativeExtension x - oldCenter_derivative‖ ≤ 750 * Σ * (1 - log Σ)`. -/
theorem m2_oldCenter_derivative_modulus (hD0_cap : ‖oldCenter_derivative‖ ≤ 20) :
    ∀ x ∈ newCenter_domain,
      ‖newCenter_derivativeExtension x - oldCenter_derivative‖ ≤
        750 * oldCenterTotalRadius * (1 - Real.log oldCenterTotalRadius) := by
  intro x hx
  have hx' : ‖x‖ ≤ radius := hx
  rw [newCenter_derivativeExtension, dif_pos hx']
  have hSig0 : 0 < oldCenterTotalRadius := m2_total_radius_in_modulus_range.1
  have hSig1 : oldCenterTotalRadius ≤ 1 / 100 := m2_total_radius_in_modulus_range.2
  have hlog_ge1 : 1 ≤ 1 - Real.log oldCenterTotalRadius := by
    have : Real.log oldCenterTotalRadius ≤ 0 := Real.log_nonpos hSig0.le (by linarith)
    linarith
  -- Step 1: ‖B_x - B_0‖ ≤ 650 Σ (1 - log Σ)
  have hB : ‖newCenter_principalDerivative x hx' - oldCenter_principalDerivative‖ ≤
      650 * oldCenterTotalRadius * (1 - Real.log oldCenterTotalRadius) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro h
    change ‖((newCenter_principalDerivative x hx' - oldCenter_principalDerivative) h).1‖ ≤ _
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro d
    rw [Real.norm_eq_abs]
    change |(newCenter_principalDerivative x hx' h).1 d - (oldCenter_principalDerivative h).1 d| ≤ _
    rw [newCenter_principalDerivative_apply, oldCenter_principalDerivative_apply]
    let G₀ := clampedCandidate oldCoefficients
    let G₁ := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
    have hG₀ : Measurable G₀ := (clampedCandidate_continuous oldCoefficients).measurable
    have hG₁ : Measurable G₁ :=
      ((clampedCandidate_continuous newCoefficients).add
        (extendedPerturbation_continuous (weightedBanachEquiv x))).measurable
    have hdiff : ∀ s ∈ Ioc (0 : ℝ) Real.pi, |G₁ s - G₀ s| ≤ oldCenterTotalRadius * s := by
      intro s hs
      have heq : G₁ s = trialProfile G₀ (weightedBanachEquiv (oldCenter_shift + x)) s :=
        newCenter_trialProfile_eq_oldCenter_shift x ⟨hs.1.le, hs.2⟩
      rw [heq]
      have hsub : trialProfile G₀ (weightedBanachEquiv (oldCenter_shift + x)) s - G₀ s =
          extendedPerturbation (weightedBanachEquiv (oldCenter_shift + x)) s := by
        dsimp only [trialProfile]; ring
      rw [hsub]
      have hv : ‖oldCenter_shift + x‖ ≤ oldCenterTotalRadius := by
        have h1 := norm_add_le oldCenter_shift x
        have h2 := oldCenter_shift_norm_le
        linarith [m2_recenter_total_radius_eq]
      exact (extendedPerturbation_abs_le _ hs.1.le).trans
        (mul_le_mul_of_nonneg_right hv hs.1.le)
    have h1_nn : ∀ s ∈ Ioc (0 : ℝ) Real.pi, 0 ≤ G₁ s :=
      fun s hs => ((clamped_new_center_margin (weightedBanachEquiv x) hx').2.2 s hs.1 hs.2).le
    exact wide_cone_principal_pointwise_le hG₀ hG₁ hSig0 hSig1
      (fun s hs => (oldCenter_wide_cone hs).1)
      (fun s hs => (oldCenter_wide_cone hs).2.1)
      (fun s hs => (oldCenter_wide_cone hs).2.2)
      h1_nn hdiff h d
  -- Step 2: ‖(D_x - D_0) - (B_x - B_0)‖ ≤ π * ‖F(x) - F(0)‖
  have hSplit : ‖(newCenter_derivativeCandidate x hx' - oldCenter_derivative) -
      (newCenter_principalDerivative x hx' - oldCenter_principalDerivative)‖ ≤
      Real.pi * ‖newCenter_residualGraph x hx' - oldCenter_residualGraph‖ := by
    have heq : (newCenter_derivativeCandidate x hx' - oldCenter_derivative) -
        (newCenter_principalDerivative x hx' - oldCenter_principalDerivative) =
        weightedMultiply (oldCenter_residualCorrectionMap - residualCorrectionMap x hx') := by
      unfold newCenter_derivativeCandidate oldCenter_derivative
      ext h d
      change ((newCenter_principalDerivative x hx' h).1 d -
          (weightedMultiply (residualCorrectionMap x hx') h).1 d -
          ((oldCenter_principalDerivative h).1 d -
           (weightedMultiply oldCenter_residualCorrectionMap h).1 d)) -
        ((newCenter_principalDerivative x hx' h).1 d - (oldCenter_principalDerivative h).1 d) =
        (weightedMultiply (oldCenter_residualCorrectionMap - residualCorrectionMap x hx') h).1 d
      simp only [weightedMultiply_apply, ContinuousMap.sub_apply]
      ring
    rw [heq]
    refine (weightedMultiply_norm _).trans ?_
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro d
    rw [Real.norm_eq_abs]
    change |(d : ℝ) * oldCenter_residualGraph.1 d - (d : ℝ) * (newCenter_residualGraph x hx').1 d| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg d.2.1, abs_sub_comm]
    have hres_d : |(newCenter_residualGraph x hx').1 d - oldCenter_residualGraph.1 d| ≤
        ‖newCenter_residualGraph x hx' - oldCenter_residualGraph‖ := by
      simpa only [Real.norm_eq_abs] using
        ContinuousMap.norm_coe_le_norm (newCenter_residualGraph x hx' - oldCenter_residualGraph).1 d
    exact mul_le_mul d.2.2 hres_d (abs_nonneg _) Real.pi_pos.le
  -- Step 3: Combine via `m2_derivative_modulus_of_boundary_and_ode`
  exact m2_derivative_modulus_of_boundary_and_ode
    (norm_nonneg oldCenter_derivative) hD0_cap hB (m2_residual_diff_ode_bound hx) hSplit

/-- End-to-end `m = 2` existence theorem with `hMod` COMPLETELY ELIMINATED:
only the Woodbury preconditioner factorization, `‖oldCenter_derivative‖ ≤ 20`, and the
scalar residual / operator certificates remain. -/
theorem m2_existence_of_woodbury_and_residual_certificates_no_hMod
    (D_op D_inv S_op S_inv P_N T M_res : WeightedBanach →L[ℝ] WeightedBanach)
    (hD0_eq : oldCenter_derivative = D_op.comp (ContinuousLinearMap.id ℝ WeightedBanach + T) - M_res)
    (hD0_cap : ‖oldCenter_derivative‖ ≤ 20)
    (hD_left : D_inv.comp D_op = ContinuousLinearMap.id ℝ WeightedBanach)
    (hD_right : D_op.comp D_inv = ContinuousLinearMap.id ℝ WeightedBanach)
    (hS_left : S_inv.comp S_op = ContinuousLinearMap.id ℝ WeightedBanach)
    (hS_right : S_op.comp S_inv = ContinuousLinearMap.id ℝ WeightedBanach)
    (hS_def : S_op = ContinuousLinearMap.id ℝ WeightedBanach + P_N.comp T)
    {aS S_norm ZT Y0 : ℝ}
    (haS : 22806685388786718 / 1000000000000000000 ≤ aS)
    (hDinv : ‖D_inv‖ ≤ 1 / aS)
    (hSinv : ‖S_inv‖ ≤ S_norm)
    (hS_cap : S_norm ≤ 21602158450682189 / 1000000000000000)
    (hZT : ‖S_inv.comp ((ContinuousLinearMap.id ℝ WeightedBanach - P_N).comp T)‖ ≤ ZT)
    (hZT_cap : ZT ≤ 854852419499551741 / 1000000000000000000)
    (hY0_nn : 0 ≤ Y0)
    (hY0_cap : Y0 ≤ 2455243848902596 / 1000000000000000000000000)
    (hMres : ‖M_res‖ ≤ Real.pi * Y0)
    (hRes : ‖newCenter_residualExtension 0‖ ≤ residualCap) :
    ∃ x ∈ newCenter_domain, CertifiedTwoCornerGeometry
      (trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)) := by
  refine m2_existence_of_woodbury_and_residual_certificates D_op D_inv S_op S_inv P_N T M_res
    hD_left hD_right hS_left hS_right hS_def haS hDinv hSinv hS_cap hZT hZT_cap hY0_nn hY0_cap
    hMres hRes ?_
  rw [← hD0_eq]
  exact m2_oldCenter_derivative_modulus hD0_cap

#print axioms oldCenter_shift_norm_le
#print axioms m2_residual_diff_ode_bound
#print axioms m2_oldCenter_derivative_modulus
#print axioms m2_existence_of_woodbury_and_residual_certificates_no_hMod
end VortexM2
