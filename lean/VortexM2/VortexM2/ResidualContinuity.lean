import VortexM2.DiagonalOperator
open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2

noncomputable abbrev phaseMeasure : Measure ℝ := volume.restrict (Ioc 0 Real.pi)
noncomputable abbrev heightMeasure (Y : ℝ) : Measure ℝ := volume.restrict (Ioc 0 Y)
abbrev heightSubgraph (G : ℝ → ℝ) : Set (ℝ × ℝ) := {p | p.2≤G p.1}

theorem measurableSet_heightSubgraph {G : ℝ → ℝ} (hG : Measurable G) :
    MeasurableSet (heightSubgraph G) := measurableSet_le measurable_snd (hG.comp measurable_fst)

theorem residual_product_representation {G : ℝ → ℝ} {d t Y : ℝ} (hG : Measurable G)
    (hd : d∈Icc 0 Real.pi) (ht : 0≤t) (hY : 0≤Y)
    (h0 : ∀ s∈Ioc 0 Real.pi, 0≤G s) (hcap : ∀ s∈Ioc 0 Real.pi, G s≤Y) :
    unnormalizedResidual G d t =
      (1/(4*Real.pi))*(∫ p, (heightSubgraph G).indicator
        (fun p => Real.exp (-p.2)*kernelCorrected d t p.1 p.2) p ∂(phaseMeasure.prod (heightMeasure Y))) := by
  let K := (heightSubgraph G).indicator (fun p => Real.exp (-p.2)*kernelCorrected d t p.1 p.2)
  have hi : Integrable K (phaseMeasure.prod (heightMeasure Y)) :=
    (kernelCorrected_weighted_rectangle hd.1 hd.2 ht hY).indicator (measurableSet_heightSubgraph hG)
  rw [unnormalizedResidual,(corrected_subgraph_fubini hG hd.1 hd.2 ht hY h0 hcap).2]
  simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le,intervalIntegral.integral_of_le hY]
  rw [integral_prod_symm K hi]
  rfl

theorem weighted_W_rectangle {d t Y : ℝ} (hd : d∈Icc 0 Real.pi) (ht : 0≤t) (hY : 0≤Y) :
    Integrable (fun p : ℝ × ℝ => Real.exp (-p.2)*kernelW d t p.1 p.2)
      (phaseMeasure.prod (heightMeasure Y)) := by
  let e : ℝ × ℝ → ℝ := fun p => Real.exp (-p.2)
  have he : Measurable e := Real.continuous_exp.measurable.comp measurable_snd.neg
  have hbb : ∀ᵐ p ∂phaseMeasure.prod (heightMeasure Y), ‖e p‖≤(1:ℝ) := by
    have hy := ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 Y) measurableSet_Ioc
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le he.norm measurable_const)).mpr ?_
    refine ae_of_all _ ?_
    intro s
    filter_upwards [hy] with y hy
    change ‖Real.exp (-y)‖≤1
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),←Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith [hy.1])
  exact (kernelW_rectangle_integrable hd.1 hd.2 ht hY).bdd_mul' he.aestronglyMeasurable hbb

theorem residual_W_rectangle_difference {d e t u δ Y : ℝ}
    (hd : d∈Icc 0 Real.pi) (he : e∈Icc 0 Real.pi) (ht : 0≤t) (hu : 0≤u) (hY : 0≤Y)
    (hδ : 0<δ) (hde : |e-d|≤δ) (htu : |u-t|≤δ) :
    (∫ p : ℝ × ℝ, |Real.exp (-p.2)*kernelW e u p.1 p.2-Real.exp (-p.2)*kernelW d t p.1 p.2|
      ∂(phaseMeasure.prod (heightMeasure Y))) ≤
    Y*(2*δ*Real.pi+4*logKernelL1Modulus (2*δ)+δ*(∫ s in (0:ℝ)..Real.pi, kernelWEnvelope d t Y s)) := by
  let W := fun p : ℝ × ℝ => Real.exp (-p.2)*kernelW e u p.1 p.2-Real.exp (-p.2)*kernelW d t p.1 p.2
  let B := 2*δ*Real.pi+4*logKernelL1Modulus (2*δ)+δ*(∫ s in (0:ℝ)..Real.pi, kernelWEnvelope d t Y s)
  have hi : Integrable (fun p => |W p|) (phaseMeasure.prod (heightMeasure Y)) :=
    ((weighted_W_rectangle he hu hY).sub (weighted_W_rectangle hd ht hY)).abs
  change (∫ p, |W p| ∂(phaseMeasure.prod (heightMeasure Y)))≤Y*B
  rw [integral_prod_symm _ hi]
  have hb : ∀ᵐ y ∂heightMeasure Y, (∫ s, |W (s,y)| ∂phaseMeasure) ≤ B := by
    have hy := ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 Y) measurableSet_Ioc
    filter_upwards [hy] with y hy
    rw [←intervalIntegral.integral_of_le Real.pi_pos.le]
    exact weighted_kernelW_L1_bound (G:=fun _ => y) (H:=fun _ => y)
      measurable_const measurable_const hd he ht hu hδ hde htu
      (fun _ _ => hy.1.le) (fun _ _ => hy.1.le) (fun _ _ => hy.2) (fun _ _ => hy.2)
      (fun _ _ => by simp [hδ.le])
  refine (integral_mono_ae hi.integral_prod_right (integrable_const B) hb).trans_eq ?_
  rw [integral_const]
  simp [heightMeasure,measureReal_def,ENNReal.toReal_ofReal hY,mul_comm]

theorem residual_shift_bound {G : ℝ → ℝ} {d e t u δ Y : ℝ}
    (hG : Measurable G) (hd : d∈Icc 0 Real.pi) (he : e∈Icc 0 Real.pi)
    (ht : 0≤t) (hu : 0≤u) (hY : 0≤Y)
    (h0 : ∀ s∈Ioc 0 Real.pi, 0≤G s) (hcap : ∀ s∈Ioc 0 Real.pi, G s≤Y)
    (hδ : 0<δ) (hde : |e-d|≤δ) (htu : |u-t|≤δ) :
    |unnormalizedResidual G e u-unnormalizedResidual G d t| ≤
      (1/(4*Real.pi))*(Y*(2*δ*Real.pi+4*logKernelL1Modulus (2*δ)+
        δ*(∫ s in (0:ℝ)..Real.pi, kernelWEnvelope d t Y s))+
        2*δ*(∫ p : ℝ × ℝ, |Real.exp (-p.2)*kernelU p.1 p.2| ∂(phaseMeasure.prod (heightMeasure Y)))) := by
  let μ := phaseMeasure.prod (heightMeasure Y)
  let S := heightSubgraph G
  let K := fun d t (p : ℝ × ℝ) => Real.exp (-p.2)*kernelCorrected d t p.1 p.2
  let W := fun p : ℝ × ℝ => Real.exp (-p.2)*kernelW e u p.1 p.2-Real.exp (-p.2)*kernelW d t p.1 p.2
  let U := fun p : ℝ × ℝ => Real.exp (-p.2)*kernelU p.1 p.2
  have hiW : Integrable W μ := (weighted_W_rectangle he hu hY).sub (weighted_W_rectangle hd ht hY)
  have hiU : Integrable U μ := angular_integrand_rectangle_integrable (M:=Y)
  have hS : MeasurableSet S := measurableSet_heightSubgraph hG
  have hi1 : Integrable (S.indicator (K d t)) μ :=
    (kernelCorrected_weighted_rectangle hd.1 hd.2 ht hY).indicator hS
  have hi2 : Integrable (S.indicator (K e u)) μ :=
    (kernelCorrected_weighted_rectangle he.1 he.2 hu hY).indicator hS
  have hCorr : |correctionH u-correctionH t|≤δ := by
    unfold correctionH
    rw [show 1-Real.exp (-u)-(1-Real.exp (-t))=-(Real.exp (-u)-Real.exp (-t)) by ring,abs_neg]
    exact (abs_exp_neg_sub_le hu ht).trans htu
  have hpt (p : ℝ × ℝ) :
      |S.indicator (K e u) p - S.indicator (K d t) p| ≤ |W p|+(2*δ)*|U p| := by
    by_cases hp : p∈S
    · simp only [indicator_of_mem hp]
      have heq : K e u p-K d t p = W p-(2*(correctionH u-correctionH t))*U p := by
        dsimp only [K,W,U,kernelCorrected]
        ring
      rw [heq]
      refine (abs_sub _ _).trans (add_le_add_left ?_ _)
      rw [abs_mul (2*(correctionH u-correctionH t)) (U p),
        abs_mul (2:ℝ) (correctionH u-correctionH t), abs_of_pos (by norm_num : 0<(2:ℝ))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCorr (by norm_num)) (abs_nonneg _)
    · simp only [indicator_of_not_mem hp,sub_zero,abs_zero]
      positivity
  have hWrect := residual_W_rectangle_difference hd he ht hu hY hδ hde htu
  have h1 : |∫ p, S.indicator (K e u) p-S.indicator (K d t) p ∂μ| ≤
      (∫ p, |W p| ∂μ)+(2*δ)*(∫ p, |U p| ∂μ) := by
    have h1 := (norm_integral_le_integral_norm (μ:=μ)
      (f:=fun p => S.indicator (K e u) p-S.indicator (K d t) p))
    simp only [Real.norm_eq_abs] at h1
    refine h1.trans ((integral_mono_ae (hi2.sub hi1).abs (hiW.abs.add (hiU.abs.const_mul _))
      (Eventually.of_forall hpt)).trans_eq ?_)
    change (∫ p, |W p|+(2*δ)*|U p| ∂μ) = _
    rw [integral_add hiW.abs (hiU.abs.const_mul _),integral_const_mul]
  rw [residual_product_representation hG he hu hY h0 hcap,residual_product_representation hG hd ht hY h0 hcap,
    ←mul_sub,←integral_sub hi2 hi1,abs_mul,abs_of_pos (by positivity : 0<1/(4*Real.pi))]
  exact mul_le_mul_of_nonneg_left (h1.trans (add_le_add_right hWrect _)) (by positivity)

theorem unnormalizedResidual_continuousOn {G : ℝ → ℝ} {Y : ℝ} (hG : Measurable G) (hY : 0≤Y)
    (h0 : ∀ s∈Ioc 0 Real.pi, 0≤G s) (hcap : ∀ s∈Ioc 0 Real.pi, G s≤Y) :
    ContinuousOn (fun p : ℝ × ℝ => unnormalizedResidual G p.1 p.2)
      (Icc 0 Real.pi ×ˢ Ici 0) := by
  intro p hp
  apply (Metric.continuousWithinAt_iff).mpr
  intro ε hε
  let K := ∫ s in (0:ℝ)..Real.pi, kernelWEnvelope p.1 p.2 Y s
  let U := ∫ q : ℝ × ℝ, |Real.exp (-q.2)*kernelU q.1 q.2| ∂(phaseMeasure.prod (heightMeasure Y))
  let F := fun δ : ℝ => (1/(4*Real.pi))*(Y*(2*δ*Real.pi+4*logKernelL1Modulus (2*δ)+δ*K)+2*δ*U)
  have hδ0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have h2 : Tendsto (fun δ : ℝ => 2*δ) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [mul_zero] using hδ0.const_mul 2,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_pos (by norm_num) (show 0<x from hx)
  have hF : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [F,Function.comp_apply,mul_zero,zero_mul,add_zero] using
      (((((hδ0.const_mul 2).mul_const Real.pi).add ((logKernelL1Modulus_zero.comp h2).const_mul 4)).add
        (hδ0.mul_const K)).const_mul Y |>.add ((hδ0.const_mul 2).mul_const U)).const_mul (1/(4*Real.pi))
  have hpos : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0<δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hFδ⟩ := (hpos.and (hF.eventually_lt_const hε)).exists
  refine ⟨δ,hδ,?_⟩
  intro q hq hdist
  have hdist₁ : |q.1-p.1| ≤ δ := by
    have hh := (show dist q.1 p.1 ≤ dist q p by rw [Prod.dist_eq]; exact le_max_left _ _)
    rw [Real.dist_eq] at hh
    exact hh.trans hdist.le
  have hdist₂ : |q.2-p.2| ≤ δ := by
    have hh := (show dist q.2 p.2 ≤ dist q p by rw [Prod.dist_eq]; exact le_max_right _ _)
    rw [Real.dist_eq] at hh
    exact hh.trans hdist.le
  rw [Real.dist_eq]
  exact (residual_shift_bound hG hp.1 hq.1 hp.2 hq.2 hY h0 hcap hδ hdist₁ hdist₂).trans_lt hFδ

theorem normalizedResidual_continuousOn_positive {G : ℝ → ℝ} {Y : ℝ}
    (hG : Measurable G) (hY : 0≤Y) (hc : ContinuousOn G (Ioc 0 Real.pi))
    (h0 : ∀ s∈Ioc 0 Real.pi, 0≤G s) (hcap : ∀ s∈Ioc 0 Real.pi, G s≤Y) :
    ContinuousOn (fun d => unnormalizedResidual G d (G d)/(d^2*endpointWeight d)) (Ioc 0 Real.pi) := by
  have hh : ContinuousOn (fun d => unnormalizedResidual G d (G d)) (Ioc 0 Real.pi) := by
    apply (unnormalizedResidual_continuousOn hG hY h0 hcap).comp (continuousOn_id.prodMk hc)
    intro d hd
    exact ⟨⟨hd.1.le,hd.2⟩,h0 d hd⟩
  have hd : ContinuousOn (fun d => Real.pi/d) (Ioc 0 Real.pi) :=
    continuousOn_const.div continuousOn_id (fun d hd => ne_of_gt hd.1)
  have hw : ContinuousOn endpointWeight (Ioc 0 Real.pi) :=
    continuousOn_const.add (hd.log (fun d hd => (div_pos Real.pi_pos hd.1).ne'))
  refine hh.div ((continuousOn_id.pow 2).mul hw) (fun d hd => ?_)
  have hl := endpointWeight_ge_one (⟨d,hd.1.le,hd.2⟩ : PhaseInterval) hd.1
  exact mul_ne_zero (pow_ne_zero _ hd.1.ne') (by linarith)

noncomputable def continuousResidual (G : ℝ → ℝ) (d : ℝ) : ℝ :=
  if d=0 then 0 else unnormalizedResidual G d (G d)/(d^2*endpointWeight d)

theorem continuousResidual_continuousOn {G : ℝ → ℝ} {Y : ℝ}
    (hG : Measurable G) (hY : 0≤Y) (hc : ContinuousOn G (Ioc 0 Real.pi))
    (h0 : ∀ s∈Ioc 0 Real.pi, 0≤G s) (hcap : ∀ s∈Ioc 0 Real.pi, G s≤Y)
    (hcone : ∀ s∈Ioc 0 Real.pi, G s≤5*s)
    (h : Tendsto (fun d => G d/d) (𝓝[>] (0:ℝ)) (𝓝 1)) :
    ContinuousOn (continuousResidual G) (Icc 0 Real.pi) := by
  have hs : Icc (0:ℝ) Real.pi = insert 0 (Ioc 0 Real.pi) := by
    ext d
    constructor
    · intro hd
      rcases eq_or_lt_of_le hd.1 with h | h
      · exact mem_insert_iff.mpr (Or.inl h.symm)
      · exact mem_insert_of_mem _ ⟨h,hd.2⟩
    · rintro (h|h)
      · exact h.symm ▸ ⟨le_rfl,Real.pi_pos.le⟩
      · exact ⟨h.1.le,h.2⟩
  rw [hs]
  intro d hd
  rw [continuousWithinAt_insert]
  rcases mem_insert_iff.mp hd with rfl|hd
  · have hh := residual_tendsto_zero_on_right hG hY h0 hcap hcone h
    change Tendsto _ _ (𝓝 (continuousResidual G 0))
    rw [continuousResidual,if_pos rfl]
    apply (hh.mono_left (nhdsWithin_mono 0 (fun _ hx => hx.1))).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [continuousResidual,ne_of_gt (show x∈Ioc (0:ℝ) Real.pi from hx).1]
  · have hh := normalizedResidual_continuousOn_positive hG hY hc h0 hcap d hd
    exact hh.congr (fun x hx => by simp [continuousResidual,hx.1.ne']) (by simp [continuousResidual,hd.1.ne'])

theorem newCenter_residual_continuous (x : WeightedBanach) (hx : ‖x‖ ≤ radius) :
    let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
    ContinuousOn (continuousResidual G) (Icc 0 Real.pi) := by
  dsimp only
  let xg := weightedBanachEquiv x
  let G := trialProfile (clampedCandidate newCoefficients) xg
  have hx' : ‖xg.1‖ ≤ 1/200000000 := hx
  obtain ⟨hz,hder,hpositive⟩ := clamped_new_center_margin xg hx'
  have hm : Measurable G := ((clampedCandidate_continuous newCoefficients).add
    (extendedPerturbation_continuous xg)).measurable
  have hcone (s : ℝ) (hs : s ∈ Ioc (0:ℝ) Real.pi) : G s ≤ 5*s := by
    have hU := newCenter_upper_cone hs.1 hs.2
    have hX := (extendedPerturbation_abs_le xg hs.1.le).trans
      (mul_le_mul_of_nonneg_right hx' hs.1.le)
    change clampedCandidate newCoefficients s+extendedPerturbation xg s ≤ 5*s
    linarith [le_abs_self (extendedPerturbation xg s),hs.1]
  have hlim : Tendsto (fun d : ℝ => G d/d) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    rw [hasDerivWithinAt_iff_tendsto_slope] at hder
    have he : Ici (0:ℝ) \ {0} = Ioi 0 := by
      ext d
      simp only [mem_diff, mem_Ici, mem_singleton_iff, mem_Ioi]
      exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2),fun h => ⟨h.le,h.ne'⟩⟩
    rw [he] at hder
    apply hder.congr'
    exact Eventually.of_forall (fun d => by rw [slope_def_field,hz,sub_zero,sub_zero])
  have hc : Continuous G := (clampedCandidate_continuous newCoefficients).add
    (extendedPerturbation_continuous xg)
  exact continuousResidual_continuousOn hm (Y := 5*Real.pi) (by positivity) hc.continuousOn
    (fun s hs => (hpositive s hs.1 hs.2).le)
    (fun s hs => (hcone s hs).trans (mul_le_mul_of_nonneg_left hs.2 (by norm_num)))
    hcone hlim



noncomputable def newCenter_residualGraph (x : WeightedBanach) (hx : ‖x‖≤radius) : WeightedBanach :=
  ⟨⟨(fun d => continuousResidual (trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)) d),
    (newCenter_residual_continuous x hx).restrict⟩, by simp [weightedSubspace,zeroPhase,continuousResidual]⟩

theorem newCenter_residualGraph_apply (x : WeightedBanach) (hx : ‖x‖≤radius) (d : PhaseInterval)
    (hd : 0<(d:ℝ)) :
    (newCenter_residualGraph x hx).1 d =
      normalizedResidual (clampedCandidate newCoefficients) (weightedBanachEquiv x) d := by
  simp [newCenter_residualGraph,continuousResidual,hd.ne',normalizedResidual]

noncomputable def residualCorrectionMap (x : WeightedBanach) (hx : ‖x‖≤radius) : C(PhaseInterval,ℝ) :=
  ⟨fun d => (d:ℝ)*(newCenter_residualGraph x hx).1 d,
    continuous_subtype_val.mul (newCenter_residualGraph x hx).1.continuous⟩

noncomputable def newCenter_derivativeCandidate (x : WeightedBanach) (hx : ‖x‖≤radius) :
    WeightedBanach →L[ℝ] WeightedBanach :=
  newCenter_principalDerivative x hx-weightedMultiply (residualCorrectionMap x hx)

theorem newCenter_derivativeCandidate_evaluated (x h : WeightedBanach) (d : PhaseInterval)
    (hx : ‖x‖≤radius) (hd : 0<(d:ℝ)) :
    HasDerivAt (fun q : ℝ => normalizedResidual (clampedCandidate newCoefficients)
      (weightedBanachEquiv (x+q • h)) d)
      ((newCenter_derivativeCandidate x hx h).1 d) 0 := by
  have hD := newCenter_directional_principal_plus_residual x h d hd hx
  change HasDerivAt _ ((newCenter_principalDerivative x hx h).1 d-
    (weightedMultiply (residualCorrectionMap x hx) h).1 d) _
  rw [weightedMultiply_apply]
  change HasDerivAt _ ((newCenter_principalDerivative x hx h).1 d-
    (d:ℝ)*(newCenter_residualGraph x hx).1 d*h.1 d) _
  rw [newCenter_residualGraph_apply x hx d hd]
  exact hD

#print axioms residual_product_representation
#print axioms residual_W_rectangle_difference
#print axioms residual_shift_bound
#print axioms continuousResidual_continuousOn
#print axioms newCenter_residualGraph_apply
#print axioms newCenter_derivativeCandidate_evaluated
end VortexM2
