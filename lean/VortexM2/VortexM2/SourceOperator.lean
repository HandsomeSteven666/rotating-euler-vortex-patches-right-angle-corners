import VortexM2.SourceContinuity
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2

noncomputable abbrev sourceDirection (h : WeightedBanach) : ℝ → ℝ :=
  extendedPerturbation (weightedBanachEquiv h)

noncomputable def sourcePointFunctional {G : ℝ → ℝ} {Y : ℝ}
    (hG : Measurable G)
    (h0 : ∀ s∈Ioc 0 Real.pi, 0≤G s) (hY : ∀ s∈Ioc 0 Real.pi, G s≤Y)
    (hcone : ∀ s∈Ioc 0 Real.pi, G s≤5*s) (d : PhaseInterval) :
    WeightedBanach →L[ℝ] ℝ := by
  let Q := fun h => continuousSourceRow G (sourceDirection h) d
  have hI (hp : 0<(d:ℝ)) (h : WeightedBanach) :
      IntervalIntegrable (fun s => sourceDirection h s*
          (Real.exp (-(G s))*kernelCorrected d (G d) s (G s))) volume 0 Real.pi :=
    source_tangent_intervalIntegrable hG
      ((extendedPerturbation_continuous (weightedBanachEquiv h)).measurable) d.2
      (h0 _ ⟨hp,d.2.2⟩) (norm_nonneg (h:WeightedBanach)) h0 hY hcone
      (fun s hs => extendedPerturbation_abs_le (weightedBanachEquiv h) hs.1.le)
  have hsum (v w : WeightedBanach) (s : ℝ) :
      sourceDirection (v+w) s=sourceDirection v s+sourceDirection w s := by
    change s*(v.1 (clampPhase s)+w.1 (clampPhase s))=_
    change _=s*v.1 (clampPhase s)+s*w.1 (clampPhase s)
    ring
  have hsmul (r : ℝ) (v : WeightedBanach) (s : ℝ) :
      sourceDirection (r • v) s=r*sourceDirection v s := by
    change s*(r*v.1 (clampPhase s))=r*(s*v.1 (clampPhase s))
    ring
  let T : WeightedBanach →ₗ[ℝ] ℝ :=
    { toFun := Q
      map_add' := fun x y => by
        by_cases hh : (d:ℝ)=0
        · simp [Q,continuousSourceRow,hh]
        · have hd : 0<(d:ℝ) := lt_of_le_of_ne d.2.1 (Ne.symm hh)
          simp only [Q,continuousSourceRow,if_neg hh,sourceDerivativeRow,hsum,add_mul]
          rw [intervalIntegral.integral_add (hI hd x) (hI hd y),mul_add]
      map_smul' := fun r x => by
        by_cases hh : (d:ℝ)=0
        · simp [Q,continuousSourceRow,hh]
        · have hd : 0<(d:ℝ) := lt_of_le_of_ne d.2.1 (Ne.symm hh)
          simp only [Q,continuousSourceRow,if_neg hh,sourceDerivativeRow,hsmul,
            mul_assoc r, RingHom.id_apply, smul_eq_mul]
          rw [intervalIntegral.integral_const_mul]
          ring }
  apply T.mkContinuous (max 0 (normalizedSourceMass G d (G d)/5))
  intro h
  change |Q h|≤_
  by_cases hd : (d:ℝ)=0
  · simp only [Q,continuousSourceRow,hd,if_true,abs_zero]
    exact mul_nonneg (le_max_left (0:ℝ) _) (norm_nonneg (h : WeightedBanach))
  · have hdp : 0<(d:ℝ) := lt_of_le_of_ne d.2.1 (Ne.symm hd)
    have hbound := sourceRow_norm_le_mass hG
      ((extendedPerturbation_continuous (weightedBanachEquiv h)).measurable) d.2 hdp
      (h0 _ ⟨hdp,d.2.2⟩) (norm_nonneg (h:WeightedBanach)) h0 hY hcone
      (fun s hs => extendedPerturbation_abs_le (weightedBanachEquiv h) hs.1.le)
    simp only [Q,continuousSourceRow,if_neg hd]
    refine hbound.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
    ring

theorem sourcePointFunctional_apply {G : ℝ → ℝ} {Y : ℝ}
    (hG : Measurable G)
    (h0 : ∀ s∈Ioc 0 Real.pi, 0≤G s) (hY : ∀ s∈Ioc 0 Real.pi, G s≤Y)
    (hcone : ∀ s∈Ioc 0 Real.pi, G s≤5*s) (d : PhaseInterval) (h : WeightedBanach) :
    sourcePointFunctional hG h0 hY hcone d h=continuousSourceRow G (sourceDirection h) d := rfl

noncomputable def sourceGraphOperator {G : ℝ → ℝ} {Y : ℝ} (hG : Measurable G)
    (hc : ContinuousOn G (Ioc 0 Real.pi))
    (h0 : ∀ s∈Ioc 0 Real.pi, 0≤G s) (hY : ∀ s∈Ioc 0 Real.pi, G s≤Y)
    (hcone : ∀ s∈Ioc 0 Real.pi, G s≤5*s)
    (h : Tendsto (fun d => G d/d) (𝓝[>] (0:ℝ)) (𝓝 1)) :
    WeightedBanach →L[ℝ] WeightedBanach := by
  let P := sourcePointFunctional hG h0 hY hcone
  let V : WeightedBanach → C(PhaseInterval,ℝ) := fun x =>
    ⟨fun d => P d x, by
      simp only [P,sourcePointFunctional_apply]
      exact (continuousSourceRow_continuousOn hG
        (extendedPerturbation_continuous (weightedBanachEquiv x)).measurable
        (norm_nonneg (x:WeightedBanach)) hc h0 hY hcone
        (fun s hs => extendedPerturbation_abs_le (weightedBanachEquiv x) hs.1.le) h).restrict⟩
  have hpoint (x : WeightedBanach) : ∃ C, ∀ d : PhaseInterval, ‖P d x‖≤C :=
    ⟨‖V x‖,fun d => ContinuousMap.norm_coe_le_norm (V x) d⟩
  let C := Classical.choose (banach_steinhaus hpoint)
  have hC : ∀ d : PhaseInterval, ‖P d‖≤C := Classical.choose_spec (banach_steinhaus hpoint)
  let T : WeightedBanach →ₗ[ℝ] WeightedBanach :=
    { toFun := fun x => ⟨V x,by
        change P zeroPhase x=0
        rw [show P zeroPhase x=continuousSourceRow G (sourceDirection x) zeroPhase by
          exact sourcePointFunctional_apply hG h0 hY hcone zeroPhase x]
        simp [continuousSourceRow,zeroPhase]⟩
      map_add' := fun x y => by
        apply Subtype.ext
        ext d
        change P d (x+y)=P d x+P d y
        exact map_add (P d) x y
      map_smul' := fun r x => by
        apply Subtype.ext
        ext d
        change P d (r • x)=r*P d x
        exact map_smul (P d) r x }
  apply T.mkContinuous (max 0 C)
  intro x
  change ‖V x‖≤max 0 C * ‖x‖
  apply (ContinuousMap.norm_le _ (mul_nonneg (le_max_left _ _) (norm_nonneg _))).mpr
  intro d
  change ‖P d x‖≤_
  exact ((P d).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right ((hC d).trans (le_max_right _ _)) (norm_nonneg _))

noncomputable def newCenter_sourceGraphOperator (x : WeightedBanach) (hx : ‖x‖ ≤ radius) :
    WeightedBanach →L[ℝ] WeightedBanach := by
  let xg := weightedBanachEquiv x
  let G := trialProfile (clampedCandidate newCoefficients) xg
  have hx' : ‖xg.1‖ ≤ 1/200000000 := hx
  have hmarg := clamped_new_center_margin xg hx'
  have hz := hmarg.1
  have hder := hmarg.2.1
  have hpositive := hmarg.2.2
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
  exact sourceGraphOperator hm hc.continuousOn (Y := 5*Real.pi)
    (fun s hs => (hpositive s hs.1 hs.2).le)
    (fun s hs => (hcone s hs).trans (mul_le_mul_of_nonneg_left hs.2 (by norm_num)))
    hcone hlim



theorem sourceGraphOperator_apply {G : ℝ → ℝ} {Y : ℝ} (hG : Measurable G)
    (hc : ContinuousOn G (Ioc 0 Real.pi))
    (h0 : ∀ s∈Ioc 0 Real.pi, 0≤G s) (hY : ∀ s∈Ioc 0 Real.pi, G s≤Y)
    (hcone : ∀ s∈Ioc 0 Real.pi, G s≤5*s)
    (h : Tendsto (fun d => G d/d) (𝓝[>] (0:ℝ)) (𝓝 1))
    (x : WeightedBanach) (d : PhaseInterval) :
    (sourceGraphOperator hG hc h0 hY hcone h x).1 d =
      continuousSourceRow G (sourceDirection x) d := rfl

theorem newCenter_sourceGraphOperator_apply (x : WeightedBanach) (hx : ‖x‖≤radius)
    (v : WeightedBanach) (d : PhaseInterval) :
    let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
    (newCenter_sourceGraphOperator x hx v).1 d = continuousSourceRow G (sourceDirection v) d := rfl

#print axioms sourcePointFunctional_apply
#print axioms sourceGraphOperator
#print axioms sourceGraphOperator_apply
#print axioms newCenter_sourceGraphOperator
#print axioms newCenter_sourceGraphOperator_apply
end VortexM2
