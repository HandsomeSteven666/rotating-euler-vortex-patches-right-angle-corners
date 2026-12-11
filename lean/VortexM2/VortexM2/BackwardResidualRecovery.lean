import VortexM2.FullDerivativeModulus

open Set MeasureTheory Filter
open scoped Topology BigOperators
namespace VortexM2

/-! # Step 3.1: Backward Residual Recovery (`lem:recover-Y0`) & Diagonal Factorization

Eliminates `Y0`, `M_res`, `D_op`, `D_inv`, `T`, `hD0_eq`, and `hD0_cap` purely analytically
(1A, 3 axioms `[propext, Classical.choice, Quot.sound]`):
- `log_recenter_inv_upper`: `-Real.log (1 / 625000000) < 20253262208 / 10^9`;
- `m2_backward_residual_recovery`: recovers `‖oldCenter_residualGraph‖ ≤ 2455243848902596 / 10^24`
  and `‖oldCenter_derivative‖ ≤ 20` from `hRes_tight` and `‖oldCenter_principalDerivative‖ ≤ B₀`;
- `m2_diagonal_inverse_of_multiplier_lower`: constructs exact two-sided inverse `D_inv` of
  `D_op = -weightedMultiply oldCenter_multiplierMap` with `‖D_inv‖ ≤ 1 / a_*`;
- `m2_existence_of_minimal_continuum_caps`: reduces `m = 2` existence solely to `hMult_lo`,
  `hB0_cap`, `hRes_tight`, and the Woodbury preconditioner `S_inv` for `I + P_N T`.
-/

/-- Exact upper bound `-log(1 / 625000000) < 20.253262208` via 18-term exponential series. -/
theorem log_recenter_inv_upper :
    -Real.log ((1 : ℝ) / 625000000) < (20253262208 : ℝ) / 1000000000 := by
  let b : ℝ := 20253262208 / 1000000000
  let x : ℝ := b / 32
  let s : ℝ := ∑ i ∈ Finset.range 18, x ^ i / i.factorial
  have hx : 0 ≤ x := by norm_num [x, b]
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => by positivity
  have hse : s ≤ Real.exp x := Real.sum_le_exp_of_nonneg hx 18
  have hp : s ^ 32 ≤ Real.exp b := by
    have H := pow_le_pow_left₀ hs hse 32
    rw [← Real.exp_nat_mul] at H
    have h32x : ((32 : ℕ) : ℝ) * x = b := by dsimp [x]; ring
    rwa [h32x] at H
  have hL : (625000000 : ℝ) < s ^ 32 := by
    norm_num [s, x, b, Finset.sum_range_succ, Nat.factorial_succ]
  have hlog : Real.log (625000000 : ℝ) < b :=
    (Real.log_lt_iff_lt_exp (by norm_num)).2 (hL.trans_le hp)
  rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub, neg_neg]
  exact hlog

/-- Backward residual recovery (`lem:recover-Y0`, `m = 2`):
from `‖newCenter_residualExtension 0‖ ≤ 1913037182205508 / 10^28` and
`‖oldCenter_principalDerivative‖ ≤ 15343965213305104 / 10^16`, recovers
`‖oldCenter_residualGraph‖ ≤ 2455243848902596 / 10^24`,
`‖weightedMultiply oldCenter_residualCorrectionMap‖ ≤ π * (2455243848902596 / 10^24)`,
and `‖oldCenter_derivative‖ ≤ 20`. -/
theorem m2_backward_residual_recovery
    (hB0 : ‖oldCenter_principalDerivative‖ ≤ 15343965213305104 / 10000000000000000)
    (hRes_tight : ‖newCenter_residualExtension 0‖ ≤ 1913037182205508 / 10000000000000000000000000000) :
    ‖oldCenter_residualGraph‖ ≤ 2455243848902596 / 1000000000000000000000000 ∧
    ‖weightedMultiply oldCenter_residualCorrectionMap‖ ≤
      Real.pi * (2455243848902596 / 1000000000000000000000000) ∧
    ‖oldCenter_derivative‖ ≤ 20 := by
  let δ : ℝ := 1 / 625000000
  let Y1 : ℝ := 1913037182205508 / 10000000000000000000000000000
  let B0 : ℝ := 15343965213305104 / 10000000000000000
  let Y0 : ℝ := 2455243848902596 / 1000000000000000000000000
  have hδ0 : 0 < δ := by norm_num [δ]
  have hδ_le_Sig : δ ≤ oldCenterTotalRadius := by norm_num [δ, oldCenterTotalRadius]
  have hv : ‖oldCenter_shift‖ ≤ oldCenterTotalRadius := oldCenter_shift_norm_le.trans hδ_le_Sig
  have hshift_le : ‖oldCenter_shift‖ ≤ δ := oldCenter_shift_norm_le
  have h0_mem : (0 : WeightedBanach) ∈ newCenter_domain := by
    change ‖(0 : WeightedBanach)‖ ≤ radius; rw [norm_zero]; norm_num [radius]
  have h0_norm : ‖(0 : WeightedBanach)‖ ≤ radius := h0_mem
  have hY1_graph : ‖newCenter_residualGraph 0 h0_norm‖ ≤ Y1 := by
    have heq : newCenter_residualExtension 0 = newCenter_residualGraph 0 h0_norm := by
      rw [newCenter_residualExtension, dif_pos h0_norm]
    rwa [← heq]
  -- Scalar upper bound: exp(π δ) * (Y1 + B0 δ + 650 δ * (Φ(δ) / δ)) ≤ Y0
  have hscalar : Real.exp (Real.pi * δ) * (Y1 + B0 * δ + 650 * δ * (modulusPrimitive δ / δ)) ≤ Y0 := by
    have hpi_le : Real.pi ≤ 3141592653589793239 / 1000000000000000000 := by linarith [Real.pi_lt_d20]
    have hpd_le : Real.pi * δ ≤ (3141592653589793239 / 1000000000000000000) * δ :=
      mul_le_mul_of_nonneg_right hpi_le hδ0.le
    have hexp_le : Real.exp (Real.pi * δ) ≤ 1 / (1 - (3141592653589793239 / 1000000000000000000) * δ) := by
      have h1 : 1 - Real.pi * δ ≤ Real.exp (-(Real.pi * δ)) := by linarith [Real.add_one_le_exp (-(Real.pi * δ))]
      have h2 : 0 < 1 - (3141592653589793239 / 1000000000000000000) * δ := by norm_num [δ]
      have h3 : 1 - (3141592653589793239 / 1000000000000000000) * δ ≤ Real.exp (-(Real.pi * δ)) :=
        (sub_le_sub_left hpd_le 1).trans h1
      rw [Real.exp_neg] at h3
      rw [le_div_iff₀ h2]
      have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (Real.pi * δ)).le
      rwa [mul_inv_cancel₀ (Real.exp_pos _).ne'] at h4
    have hΦ_le : modulusPrimitive δ / δ ≤ δ * (3 / 4 + (20253262208 / 1000000000 : ℝ) / 2) := by
      rw [modulusPrimitive, if_neg hδ0.ne']
      have hdiv : δ ^ 2 * (3 / 4 - Real.log δ / 2) / δ = δ * (3 / 4 - Real.log δ / 2) := by
        field_simp [hδ0.ne']; ring
      rw [hdiv]
      exact mul_le_mul_of_nonneg_left (by linarith [log_recenter_inv_upper]) hδ0.le
    have hinner : Y1 + B0 * δ + 650 * δ * (modulusPrimitive δ / δ) ≤
        Y1 + B0 * δ + 650 * δ * (δ * (3 / 4 + (20253262208 / 1000000000 : ℝ) / 2)) := by
      have h := mul_le_mul_of_nonneg_left hΦ_le (by positivity : (0 : ℝ) ≤ 650 * δ)
      linarith
    have hinner_nn : 0 ≤ Y1 + B0 * δ + 650 * δ * (modulusPrimitive δ / δ) := by
      have hlog_neg : Real.log δ ≤ 0 := Real.log_nonpos hδ0.le (by norm_num [δ])
      have hΦ_nn : 0 ≤ modulusPrimitive δ / δ := by
        rw [modulusPrimitive, if_neg hδ0.ne']
        exact div_nonneg (mul_nonneg (sq_nonneg δ) (by linarith)) hδ0.le
      dsimp only [Y1, B0, δ]; positivity
    have hprod := mul_le_mul hexp_le hinner hinner_nn (by norm_num [δ])
    have hnum : (1 / (1 - (3141592653589793239 / 1000000000000000000 : ℝ) * δ)) *
        (Y1 + B0 * δ + 650 * δ * (δ * (3 / 4 + (20253262208 / 1000000000 : ℝ) / 2))) ≤ Y0 := by
      norm_num [δ, Y1, B0, Y0]
    exact hprod.trans hnum
  -- Pointwise ODE backward recovery for every d ∈ PhaseInterval
  have hY0_norm : ‖oldCenter_residualGraph‖ ≤ Y0 := by
    change ‖oldCenter_residualGraph.1‖ ≤ Y0
    apply (ContinuousMap.norm_le _ (by norm_num [Y0])).mpr
    intro d
    by_cases hd0 : (d : ℝ) = 0
    · have hdz : d = zeroPhase := Subtype.ext hd0
      subst hdz
      have h0 : oldCenter_residualGraph.1 zeroPhase = 0 := oldCenter_residualGraph.2
      rw [h0, norm_zero]; norm_num [Y0]
    · have hd : 0 < (d : ℝ) := lt_of_le_of_ne d.2.1 (Ne.symm hd0)
      let f : ℝ → ℝ := fun τ =>
        normalizedResidual (clampedCandidate oldCoefficients) (weightedBanachEquiv (τ • oldCenter_shift)) d
      let g : ℝ → ℝ := fun τ =>
        let Gτ := trialProfile (clampedCandidate oldCoefficients) (weightedBanachEquiv (τ • oldCenter_shift))
        continuousSourceRow Gτ (sourceDirection oldCenter_shift) d -
        continuousNormalizedMultiplier Gτ d * oldCenter_shift.1 d
      let w : ℝ := (d : ℝ) * oldCenter_shift.1 d
      have hf_deriv : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt f (g τ - w * f τ) τ := by
        intro τ hτ
        have hray := oldCenter_ray_hasDerivAt hv d hd hτ
        convert hray using 1
        dsimp only [f, g, w]; ring
      have hf_cont : ContinuousOn f (Icc 0 1) := fun τ hτ =>
        (hf_deriv τ hτ).continuousAt.continuousWithinAt
      have hg_bound : ∀ τ ∈ Ioo (0 : ℝ) 1,
          |g τ| ≤ B0 * δ + (650 * δ) * (τ * δ) * (1 - Real.log (τ * δ)) := by
        intro τ hτ
        let Gτ := trialProfile (clampedCandidate oldCoefficients) (weightedBanachEquiv (τ • oldCenter_shift))
        let G₀ := clampedCandidate oldCoefficients
        have hG₀ : Measurable G₀ := (clampedCandidate_continuous oldCoefficients).measurable
        have hGτ : Measurable Gτ :=
          ((clampedCandidate_continuous oldCoefficients).add
            (extendedPerturbation_continuous (weightedBanachEquiv (τ • oldCenter_shift)))).measurable
        have hr0 : 0 < τ * δ := mul_pos hτ.1 hδ0
        have hr1 : τ * δ ≤ 1 / 100 := by
          have ha : τ * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right hτ.2.le hδ0.le
          have hb : δ ≤ 1 / 100 := by norm_num [δ]
          exact (ha.trans_eq (one_mul δ)).trans hb
        have hτv_norm : ‖(weightedBanachEquiv (τ • oldCenter_shift)).1‖ ≤ τ * δ := by
          have h1 : ‖(weightedBanachEquiv (τ • oldCenter_shift)).1‖ = ‖τ • oldCenter_shift‖ := rfl
          rw [h1]
          refine (norm_smul_le τ oldCenter_shift).trans ?_
          rw [Real.norm_eq_abs, abs_of_nonneg hτ.1.le]
          exact mul_le_mul_of_nonneg_left hshift_le hτ.1.le
        have hdiff_τ : ∀ s ∈ Ioc (0 : ℝ) Real.pi, |Gτ s - G₀ s| ≤ (τ * δ) * s := by
          intro s hs
          have heq : Gτ s - G₀ s = extendedPerturbation (weightedBanachEquiv (τ • oldCenter_shift)) s := by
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
          have hhalf : τ * δ ≤ 1 / 2 := hr1.trans (by norm_num)
          have hm : τ * δ * s ≤ (1 / 2 : ℝ) * s := mul_le_mul_of_nonneg_right hhalf hs.1.le
          have hdiv : (1 / 2 : ℝ) * s = s / 2 := by ring
          have hsub : 0 ≤ G₀ s - τ * δ * s := sub_nonneg.mpr (hm.trans (hdiv.le.trans hlow))
          have hadd : G₀ s - τ * δ * s ≤ Gτ s := by linarith only [hd']
          exact hsub.trans hadd
        have hprinc := wide_cone_principal_pointwise_le hG₀ hGτ hr0 hr1
          (fun s hs => (oldCenter_wide_cone hs).1)
          (fun s hs => (oldCenter_wide_cone hs).2.1)
          (fun s hs => (oldCenter_wide_cone hs).2.2)
          h1_nn hdiff_τ oldCenter_shift d
        have hB0_pt : |(oldCenter_principalDerivative oldCenter_shift).1 d| ≤ B0 * δ := by
          have h1 : |(oldCenter_principalDerivative oldCenter_shift).1 d| ≤
              ‖oldCenter_principalDerivative oldCenter_shift‖ := by
            simpa only [Real.norm_eq_abs] using
              ContinuousMap.norm_coe_le_norm (oldCenter_principalDerivative oldCenter_shift).1 d
          exact (h1.trans (oldCenter_principalDerivative.le_opNorm oldCenter_shift)).trans
            (mul_le_mul hB0 hshift_le (norm_nonneg _) (by norm_num [B0]))
        have hg_split : g τ =
            ((continuousSourceRow Gτ (sourceDirection oldCenter_shift) d -
              continuousNormalizedMultiplier Gτ d * oldCenter_shift.1 d) -
             (continuousSourceRow G₀ (sourceDirection oldCenter_shift) d -
              continuousNormalizedMultiplier G₀ d * oldCenter_shift.1 d)) +
            (oldCenter_principalDerivative oldCenter_shift).1 d := by
          rw [oldCenter_principalDerivative_apply]; dsimp only [g, Gτ, G₀]; ring
        rw [hg_split]
        have htri := abs_add_le
          ((continuousSourceRow Gτ (sourceDirection oldCenter_shift) d -
            continuousNormalizedMultiplier Gτ d * oldCenter_shift.1 d) -
           (continuousSourceRow G₀ (sourceDirection oldCenter_shift) d -
            continuousNormalizedMultiplier G₀ d * oldCenter_shift.1 d))
          ((oldCenter_principalDerivative oldCenter_shift).1 d)
        have hlog_ge1 : 0 ≤ 1 - Real.log (τ * δ) := by
          have hle1 : τ * δ ≤ 1 := hr1.trans (by norm_num)
          have hln : Real.log (τ * δ) ≤ 0 := Real.log_nonpos hr0.le hle1
          linarith only [hln]
        have hmul : 650 * (τ * δ) * (1 - Real.log (τ * δ)) * ‖oldCenter_shift‖ ≤
            (650 * δ) * (τ * δ) * (1 - Real.log (τ * δ)) := by
          have h := mul_le_mul_of_nonneg_left hshift_le (by positivity : 0 ≤ 650 * (τ * δ) * (1 - Real.log (τ * δ)))
          linarith
        linarith only [htri, hprinc, hB0_pt, hmul]
      have hback := linear_ode_backward_recovery hδ0 hf_cont
        (fun τ hτ => hf_deriv τ ⟨hτ.1.le, hτ.2.le⟩) hg_bound
      have hw_bound : |w| ≤ Real.pi * δ := by
        dsimp only [w]
        rw [abs_mul, abs_of_pos hd]
        have hv_d : |oldCenter_shift.1 d| ≤ ‖oldCenter_shift‖ := by
          simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm oldCenter_shift.1 d
        exact mul_le_mul d.2.2 (hv_d.trans hshift_le) (abs_nonneg _) Real.pi_pos.le
      have hf0 : f 0 = oldCenter_residualGraph.1 d := by
        rw [oldCenter_residualGraph_apply d hd]
        dsimp only [f]
        rw [zero_smul]
        unfold normalizedResidual
        have htr0 : trialProfile (clampedCandidate oldCoefficients) (weightedBanachEquiv 0) =
            clampedCandidate oldCoefficients := by
          funext s
          change clampedCandidate oldCoefficients s + s * (0 : WeightedBanach).1 (clampPhase s) =
            clampedCandidate oldCoefficients s
          simp
        rw [htr0]
      have hf1_eq : f 1 = (newCenter_residualGraph 0 h0_norm).1 d := by
        rw [newCenter_residualGraph_apply 0 h0_norm d hd]
        dsimp only [f]
        rw [one_smul]
        unfold normalizedResidual
        dsimp only
        have htr : trialProfile (clampedCandidate oldCoefficients) (weightedBanachEquiv oldCenter_shift) d =
            trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv 0) d := by
          have h := (newCenter_trialProfile_eq_oldCenter_shift 0 d.2).symm
          simpa only [add_zero] using h
        rw [htr]
        congr 1
        unfold unnormalizedResidual
        congr 1
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le Real.pi_pos.le] at hs
        have h := newCenter_trialProfile_eq_oldCenter_shift 0 hs
        rw [add_zero] at h
        rw [← h]
      have hf1_le : |f 1| ≤ Y1 := by
        rw [hf1_eq]
        have hcoe : |(newCenter_residualGraph 0 h0_norm).1 d| ≤ ‖newCenter_residualGraph 0 h0_norm‖ := by
          simpa only [Real.norm_eq_abs] using
            ContinuousMap.norm_coe_le_norm (newCenter_residualGraph 0 h0_norm).1 d
        exact hcoe.trans hY1_graph
      have hterm_nn : 0 ≤ |f 1| + B0 * δ + 650 * δ * (modulusPrimitive δ / δ) := by
        have hlog_neg : Real.log δ ≤ 0 := Real.log_nonpos hδ0.le (by norm_num [δ])
        have hΦ_nn : 0 ≤ modulusPrimitive δ / δ := by
          rw [modulusPrimitive, if_neg hδ0.ne']
          exact div_nonneg (mul_nonneg (sq_nonneg δ) (by linarith)) hδ0.le
        have h1 : 0 ≤ B0 * δ := by dsimp only [B0, δ]; positivity
        have h2 : 0 ≤ 650 * δ * (modulusPrimitive δ / δ) := mul_nonneg (by positivity) hΦ_nn
        linarith [abs_nonneg (f 1)]
      rw [Real.norm_eq_abs, ← hf0]
      exact hback.trans ((mul_le_mul (Real.exp_le_exp.mpr hw_bound)
        (add_le_add_right (add_le_add_right hf1_le _) _) hterm_nn (Real.exp_pos _).le).trans hscalar)
  have hMres_norm : ‖weightedMultiply oldCenter_residualCorrectionMap‖ ≤ Real.pi * Y0 := by
    refine (weightedMultiply_norm _).trans ?_
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro d
    rw [Real.norm_eq_abs]
    change |(d : ℝ) * oldCenter_residualGraph.1 d| ≤ Real.pi * Y0
    rw [abs_mul, abs_of_nonneg d.2.1]
    have h1 : |oldCenter_residualGraph.1 d| ≤ Y0 := by
      have hcoe : |oldCenter_residualGraph.1 d| ≤ ‖oldCenter_residualGraph‖ := by
        simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm oldCenter_residualGraph.1 d
      exact hcoe.trans hY0_norm
    exact mul_le_mul d.2.2 h1 (abs_nonneg _) Real.pi_pos.le
  have hD0_cap : ‖oldCenter_derivative‖ ≤ 20 := by
    unfold oldCenter_derivative
    have htri := norm_sub_le oldCenter_principalDerivative (weightedMultiply oldCenter_residualCorrectionMap)
    have hpi_le : Real.pi < 3.15 := Real.pi_lt_d2
    have hM_le : Real.pi * Y0 ≤ 3.15 * Y0 := mul_le_mul_of_nonneg_right hpi_le.le (by norm_num [Y0])
    have hnum : (15343965213305104 / 10000000000000000 : ℝ) + 3.15 * Y0 ≤ 20 := by norm_num [Y0]
    exact htri.trans ((add_le_add hB0 (hMres_norm.trans hM_le)).trans hnum)
  exact ⟨hY0_norm, hMres_norm, hD0_cap⟩

/-- Exact diagonal operator `D_op = -weightedMultiply oldCenter_multiplierMap` and its
two-sided inverse `D_inv` from any strict positive lower bound `aS ≤ oldCenter_multiplierMap d`. -/
noncomputable def oldCenter_diagOp : WeightedBanach →L[ℝ] WeightedBanach :=
  weightedMultiply (-oldCenter_multiplierMap)

noncomputable def oldCenter_diagInv {aS : ℝ} (haS_pos : 0 < aS)
    (hMult_lo : ∀ d : PhaseInterval, aS ≤ oldCenter_multiplierMap d) :
    WeightedBanach →L[ℝ] WeightedBanach :=
  let invMap : C(PhaseInterval, ℝ) :=
    ⟨fun d => -(oldCenter_multiplierMap d)⁻¹,
     (oldCenter_multiplierMap.continuous.inv₀ fun d => (lt_of_lt_of_le haS_pos (hMult_lo d)).ne').neg⟩
  weightedMultiply invMap

theorem oldCenter_diag_factorization {aS : ℝ} (haS_pos : 0 < aS)
    (hMult_lo : ∀ d : PhaseInterval, aS ≤ oldCenter_multiplierMap d) :
    let D_op := oldCenter_diagOp
    let D_inv := oldCenter_diagInv haS_pos hMult_lo
    let T := D_inv.comp oldCenter_sourceGraphOperator
    D_inv.comp D_op = ContinuousLinearMap.id ℝ WeightedBanach ∧
    D_op.comp D_inv = ContinuousLinearMap.id ℝ WeightedBanach ∧
    ‖D_inv‖ ≤ 1 / aS ∧
    oldCenter_derivative =
      D_op.comp (ContinuousLinearMap.id ℝ WeightedBanach + T) -
        weightedMultiply oldCenter_residualCorrectionMap := by
  intro D_op D_inv T
  have hne : ∀ d : PhaseInterval, oldCenter_multiplierMap d ≠ 0 :=
    fun d => (lt_of_lt_of_le haS_pos (hMult_lo d)).ne'
  have hleft : D_inv.comp D_op = ContinuousLinearMap.id ℝ WeightedBanach := by
    ext h d
    change -(oldCenter_multiplierMap d)⁻¹ * (-oldCenter_multiplierMap d * h.1 d) = h.1 d
    field_simp [hne d]
  have hright : D_op.comp D_inv = ContinuousLinearMap.id ℝ WeightedBanach := by
    ext h d
    change -oldCenter_multiplierMap d * (-(oldCenter_multiplierMap d)⁻¹ * h.1 d) = h.1 d
    field_simp [hne d]
  have hDinv : ‖D_inv‖ ≤ 1 / aS := by
    refine (weightedMultiply_norm _).trans ?_
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro d
    rw [Real.norm_eq_abs]
    change |-(oldCenter_multiplierMap d)⁻¹| ≤ 1 / aS
    rw [abs_neg, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le haS_pos (hMult_lo d))), one_div]
    exact inv_anti₀ haS_pos (hMult_lo d)
  have hD0 : oldCenter_derivative =
      D_op.comp (ContinuousLinearMap.id ℝ WeightedBanach + T) -
        weightedMultiply oldCenter_residualCorrectionMap := by
    unfold oldCenter_derivative oldCenter_principalDerivative
    ext h d
    change (oldCenter_sourceGraphOperator h).1 d - oldCenter_multiplierMap d * h.1 d -
        (weightedMultiply oldCenter_residualCorrectionMap h).1 d =
      -oldCenter_multiplierMap d * (h.1 d + -(oldCenter_multiplierMap d)⁻¹ * (oldCenter_sourceGraphOperator h).1 d) -
        (weightedMultiply oldCenter_residualCorrectionMap h).1 d
    field_simp [hne d]; ring
  exact ⟨hleft, hright, hDinv, hD0⟩

/-- Minimal-interface `m = 2` existence theorem (all analytic moduli, ODE recovery,
diagonal factorization, and `hMod` completely proved in pure 3-axiom Lean):
depends ONLY on the three continuous-quadrature enclosures at `oldCenter` / `newCenter`. -/
theorem m2_existence_of_minimal_continuum_caps
    (hMult_lo : ∀ d : PhaseInterval, 22806685388786718 / 1000000000000000000 ≤ oldCenter_multiplierMap d)
    (hB0 : ‖oldCenter_principalDerivative‖ ≤ 15343965213305104 / 10000000000000000)
    (hRes_tight : ‖newCenter_residualExtension 0‖ ≤ 1913037182205508 / 10000000000000000000000000000)
    (P_N S_inv : WeightedBanach →L[ℝ] WeightedBanach)
    (hS_left : S_inv.comp (ContinuousLinearMap.id ℝ WeightedBanach +
      P_N.comp ((oldCenter_diagInv (by norm_num) hMult_lo).comp oldCenter_sourceGraphOperator)) =
      ContinuousLinearMap.id ℝ WeightedBanach)
    (hS_right : (ContinuousLinearMap.id ℝ WeightedBanach +
      P_N.comp ((oldCenter_diagInv (by norm_num) hMult_lo).comp oldCenter_sourceGraphOperator)).comp S_inv =
      ContinuousLinearMap.id ℝ WeightedBanach)
    (hSinv : ‖S_inv‖ ≤ 21602158450682189 / 1000000000000000)
    (hZT : ‖S_inv.comp ((ContinuousLinearMap.id ℝ WeightedBanach - P_N).comp
      ((oldCenter_diagInv (by norm_num) hMult_lo).comp oldCenter_sourceGraphOperator))‖ ≤
      854852419499551741 / 1000000000000000000) :
    ∃ x ∈ newCenter_domain, CertifiedTwoCornerGeometry
      (trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)) := by
  have haS_pos : (0 : ℝ) < 22806685388786718 / 1000000000000000000 := by norm_num
  obtain ⟨_, hMres, hD0_cap⟩ := m2_backward_residual_recovery hB0 hRes_tight
  obtain ⟨hD_left, hD_right, hDinv, hD0_eq⟩ := oldCenter_diag_factorization haS_pos hMult_lo
  have hRes : ‖newCenter_residualExtension 0‖ ≤ residualCap :=
    hRes_tight.trans (by norm_num [residualCap])
  exact m2_existence_of_woodbury_and_residual_certificates_no_hMod
    oldCenter_diagOp (oldCenter_diagInv haS_pos hMult_lo)
    (ContinuousLinearMap.id ℝ WeightedBanach +
      P_N.comp ((oldCenter_diagInv haS_pos hMult_lo).comp oldCenter_sourceGraphOperator))
    S_inv P_N ((oldCenter_diagInv haS_pos hMult_lo).comp oldCenter_sourceGraphOperator)
    (weightedMultiply oldCenter_residualCorrectionMap)
    hD0_eq hD0_cap hD_left hD_right hS_left hS_right rfl
    le_rfl hDinv hSinv le_rfl hZT le_rfl (by norm_num) le_rfl hMres hRes

#print axioms log_recenter_inv_upper
#print axioms m2_backward_residual_recovery
#print axioms oldCenter_diag_factorization
#print axioms m2_existence_of_minimal_continuum_caps
end VortexM2
