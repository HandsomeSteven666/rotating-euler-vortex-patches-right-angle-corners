import VortexM2.RootMultiplierNonzero

namespace VortexM2
open Filter Set
open scoped Topology

noncomputable def actualSourceFunctional (x : WeightedBanach) (hx : ‖x‖ ≤ radius)
    (d : PhaseInterval) : WeightedBanach →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ d).comp ((Submodule.subtypeL weightedSubspace).comp
    (newCenter_sourceGraphOperator x hx))

theorem actualSourceFunctional_apply (x : WeightedBanach) (hx : ‖x‖ ≤ radius)
    (d : PhaseInterval) (v : WeightedBanach) :
    actualSourceFunctional x hx d v =
      continuousSourceRow (trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x))
        (sourceDirection v) d :=
  newCenter_sourceGraphOperator_apply x hx v d

noncomputable def sourceWeightDenominator (d : PhaseInterval) : ℝ :=
  4*Real.pi*(d:ℝ)^2*endpointWeight d

theorem sourceWeightDenominator_ne_zero (d : PhaseInterval) (hd : 0 < (d:ℝ)) :
    sourceWeightDenominator d ≠ 0 := by
  have hW := endpointWeight_ge_one d hd
  unfold sourceWeightDenominator
  positivity

noncomputable def rawSourceFunctional (x : WeightedBanach) (hx : ‖x‖ ≤ radius)
    (d : PhaseInterval) : WeightedBanach →L[ℝ] ℝ :=
  sourceWeightDenominator d • actualSourceFunctional x hx d

theorem rawSourceFunctional_apply (x : WeightedBanach) (hx : ‖x‖ ≤ radius)
    (d : PhaseInterval) (hd : 0 < (d:ℝ)) (v : WeightedBanach) :
    rawSourceFunctional x hx d v =
      let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
      unnormalizedSourceRow G (sourceDirection v) d (G d) := by
  unfold rawSourceFunctional
  rw [ContinuousLinearMap.smul_apply,actualSourceFunctional_apply]
  simp only [continuousSourceRow,if_neg hd.ne',sourceDerivativeRow,unnormalizedSourceRow,smul_eq_mul]
  have hn := sourceWeightDenominator_ne_zero d hd
  unfold sourceWeightDenominator at hn ⊢
  field_simp

#print axioms rawSourceFunctional_apply
end VortexM2

namespace VortexM2
open Filter Set
open scoped Topology

theorem rawSourceFunctional_continuousAt_positive (x : WeightedBanach) (hx : ‖x‖ ≤ radius)
    (d : PhaseInterval) (hd : 0 < (d:ℝ)) :
    ContinuousAt (rawSourceFunctional x hx) d := by
  let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
  let Y := 5*Real.pi
  have g := newCenter_goodProfile x hx
  let K := ∫ s in (0:ℝ)..Real.pi, kernelWEnvelope d (G d) Y s
  let M := Real.pi+Real.pi^2*5/2
  let B := fun δ : ℝ => Real.pi*(2*δ*Real.pi+4*logKernelL1Modulus (2*δ)+δ*K+2*δ*M)
  have hδ0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have h2 : Tendsto (fun δ : ℝ => 2*δ) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [mul_zero] using hδ0.const_mul 2,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_pos (by norm_num) (show 0<t from ht)
  have hB : Tendsto B (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [B,Function.comp_apply,mul_zero,zero_mul,add_zero] using
      (((((hδ0.const_mul 2).mul_const Real.pi).add ((logKernelL1Modulus_zero.comp h2).const_mul 4)).add
        (hδ0.mul_const K)).add ((hδ0.const_mul 2).mul_const M)).const_mul Real.pi
  change Tendsto (rawSourceFunctional x hx) (𝓝 d) (𝓝 (rawSourceFunctional x hx d))
  refine (Metric.tendsto_nhds (α := WeightedBanach →L[ℝ] ℝ)
    (u := rawSourceFunctional x hx) (a := rawSourceFunctional x hx d)).2 ?_
  intro ε hε
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0<δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hε'⟩ := (hpos.and (hB.eventually_lt_const hε)).exists
  have hV := continuous_subtype_val.continuousAt (x:=d)
  have hG := (g.continuous.comp continuous_subtype_val).continuousAt (x:=d)
  have hp := continuousAt_const.eventually_lt hV hd
  filter_upwards [hp,
    hV.eventually_mem (Metric.ball_mem_nhds _ hδ),
    hG.eventually_mem (Metric.ball_mem_nhds _ hδ)] with e he hde hGe
  rw [Metric.mem_ball,Real.dist_eq] at hde hGe
  change ‖rawSourceFunctional x hx e - rawSourceFunctional x hx d‖ < ε
  apply lt_of_le_of_lt _ (max_lt hε (show B δ < ε from hε'))
  apply ContinuousLinearMap.opNorm_le_bound _ (le_max_left 0 (B δ))
  · intro v
    change ‖rawSourceFunctional x hx e v-rawSourceFunctional x hx d v‖ ≤ _
    rw [rawSourceFunctional_apply x hx e he,rawSourceFunctional_apply x hx d hd,Real.norm_eq_abs]
    have hh (s : ℝ) (hs : s∈Ioc 0 Real.pi) : |sourceDirection v s| ≤ ‖v‖*s :=
      extendedPerturbation_abs_le (weightedBanachEquiv v) hs.1.le
    have hbound := source_row_difference_bound g.continuous.measurable
      (extendedPerturbation_continuous (weightedBanachEquiv v)).measurable d.2 e.2
      (g.nonneg d ⟨hd,d.2.2⟩) (g.nonneg e ⟨he,e.2.2⟩) (norm_nonneg v) hδ
      hde.le hGe.le g.nonneg g.cap g.cone hh
    refine (hbound.trans_eq (show _ = B δ * ‖v‖ by dsimp only [B,K,M,Y,G]; ring)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right 0 (B δ)) (norm_nonneg v)

#print axioms rawSourceFunctional_continuousAt_positive
end VortexM2

namespace VortexM2
open Filter Set
open scoped Topology

theorem actualSourceFunctional_continuousAt_positive (x : WeightedBanach) (hx : ‖x‖ ≤ radius)
    (d : PhaseInterval) (hd : 0 < (d:ℝ)) : ContinuousAt (actualSourceFunctional x hx) d := by
  have hV := continuous_subtype_val.continuousAt (x:=d)
  have hp := continuousAt_const.eventually_lt hV hd
  have hpr : ContinuousAt (fun e : PhaseInterval => Real.pi/(e:ℝ)) d :=
    continuousAt_const.div hV hd.ne'
  have hw : ContinuousAt (fun e : PhaseInterval => endpointWeight e) d :=
    continuousAt_const.add (hpr.log (div_pos Real.pi_pos hd).ne')
  have hden : ContinuousAt sourceWeightDenominator d :=
    (continuousAt_const.mul (hV.pow 2)).mul hw
  have hF := (hden.inv₀ (sourceWeightDenominator_ne_zero d hd)).smul
    (rawSourceFunctional_continuousAt_positive x hx d hd)
  apply hF.congr
  filter_upwards [hp] with e he
  rw [rawSourceFunctional,smul_smul,inv_mul_cancel₀ (sourceWeightDenominator_ne_zero e he),one_smul]

theorem actualSourceFunctional_zero (x : WeightedBanach) (hx : ‖x‖ ≤ radius) :
    actualSourceFunctional x hx zeroPhase = 0 := by
  ext v
  rw [actualSourceFunctional_apply]
  simp [continuousSourceRow,zeroPhase]

theorem actualSourceFunctional_norm_le_mass (x : WeightedBanach) (hx : ‖x‖ ≤ radius)
    (d : PhaseInterval) (hd : 0 < (d:ℝ)) :
    ‖actualSourceFunctional x hx d‖ ≤
      let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
      |normalizedSourceMass G d (G d)|/5 := by
  let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
  have g := newCenter_goodProfile x hx
  dsimp only
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [actualSourceFunctional_apply, continuousSourceRow,if_neg hd.ne',Real.norm_eq_abs]
  have hh (s : ℝ) (hs : s∈Ioc 0 Real.pi) : |sourceDirection v s| ≤ ‖v‖*s :=
    extendedPerturbation_abs_le (weightedBanachEquiv v) hs.1.le
  have hbound := sourceRow_norm_le_mass g.continuous.measurable
    (extendedPerturbation_continuous (weightedBanachEquiv v)).measurable d.2 hd
    (g.nonneg d ⟨hd,d.2.2⟩) (norm_nonneg v) g.nonneg g.cap g.cone hh
  refine hbound.trans ((mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans_eq ?_)
  ring

theorem actualSourceFunctional_continuousAt_zero (x : WeightedBanach) (hx : ‖x‖ ≤ radius) :
    ContinuousAt (actualSourceFunctional x hx) zeroPhase := by
  let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
  let M : ℝ → ℝ := fun d => normalizedSourceMass G d (G d)
  have hM : Tendsto M (𝓝[>] (0:ℝ)) (𝓝 0) :=
    newCenter_sourceMass_corner_limit x hx
  change Tendsto (actualSourceFunctional x hx) (𝓝 zeroPhase) (𝓝 (actualSourceFunctional x hx zeroPhase))
  rw [actualSourceFunctional_zero]
  refine (Metric.tendsto_nhds (α := WeightedBanach →L[ℝ] ℝ)
    (u := actualSourceFunctional x hx) (a := 0)).2 ?_
  intro ε hε
  obtain ⟨δ,hδ,hδm⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hM) (5*ε) (by positivity)
  have hV := continuous_subtype_val.continuousAt (x:=zeroPhase)
  filter_upwards [hV.eventually_mem (Metric.ball_mem_nhds _ hδ)] with e he
  change ‖actualSourceFunctional x hx e - (0 : WeightedBanach →L[ℝ] ℝ)‖ < ε
  have hsub : actualSourceFunctional x hx e - (0 : WeightedBanach →L[ℝ] ℝ) =
      actualSourceFunctional x hx e := by
    ext v
    change actualSourceFunctional x hx e v - 0 = actualSourceFunctional x hx e v
    ring
  rw [hsub]
  by_cases hz : e = zeroPhase
  · rw [hz,actualSourceFunctional_zero]
    have hzero := ContinuousLinearMap.opNorm_le_bound (0 : WeightedBanach →L[ℝ] ℝ) (show (0 : ℝ) ≤ 0 from le_rfl) (fun v => by simp)
    exact hzero.trans_lt hε
  · have hepos : 0 < (e:ℝ) := lt_of_le_of_ne e.2.1 (fun hn => hz (Subtype.ext hn.symm))
    have hsmall := hδm (show (e:ℝ) ∈ Ioi 0 from hepos) (show dist (e:ℝ) 0 < δ from he)
    rw [dist_zero_right,Real.norm_eq_abs] at hsmall
    exact (actualSourceFunctional_norm_le_mass x hx e hepos).trans_lt (by
      change |M e|/5 < ε
      linarith)

theorem actualSourceFunctional_continuous (x : WeightedBanach) (hx : ‖x‖ ≤ radius) :
    Continuous (actualSourceFunctional x hx) := by
  rw [continuous_iff_continuousAt]
  intro d
  by_cases hz : d = zeroPhase
  · rw [hz]; exact actualSourceFunctional_continuousAt_zero x hx
  · exact actualSourceFunctional_continuousAt_positive x hx d
      (lt_of_le_of_ne d.2.1 (fun hn => hz (Subtype.ext hn.symm)))

theorem source_apply_phaseBumpSeq_norm (x : WeightedBanach) (hx : ‖x‖ ≤ radius)
    (c : PhaseInterval) (hc : c ≠ zeroPhase) :
    Tendsto (fun n => newCenter_sourceGraphOperator x hx (phaseBumpSeq c hc n)) atTop (𝓝 0) :=
  weighted_norm_tendsto_zero_of_rows _ (actualSourceFunctional x hx)
    (actualSourceFunctional_continuous x hx) (fun _ _ => rfl)
    _ (phaseBumpSeq_norm c hc) (source_apply_phaseBumpSeq_pointwise x hx c · hc)

#print axioms actualSourceFunctional_continuous
#print axioms source_apply_phaseBumpSeq_norm
end VortexM2
