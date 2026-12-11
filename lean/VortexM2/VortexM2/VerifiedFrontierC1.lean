import VortexM2.FrontierChart

namespace VortexM2
open Set Filter
open scoped Topology

/-- A local regular parameterization, including coverage of nearby frontier points. -/
def RegularC1FrontierAt (D : Set ℂ) (z : ℂ) : Prop :=
  ∃ (γ : ℝ → ℂ) (t : ℝ), γ t = z ∧ ContDiffAt ℝ 1 γ t ∧ deriv γ t ≠ 0 ∧
    (∀ᶠ s in 𝓝 t, γ s ∈ frontier D) ∧
    ∀ U∈𝓝 t, ∀ᶠ w in 𝓝 z, w∈frontier D → ∃ s∈U, γ s = w

theorem rootUpperFrontier_regular
    (x : WeightedBanach) (hx : x∈newCenter_domain) (hz : newCenter_residualExtension x = 0)
    (A : WeightedBanach →L[ℝ] WeightedBanach)
    (hA : ‖newtonDerivative A (newCenter_derivativeExtension x)‖ ≤ contractionCap)
    {z : ℂ}
    (hf : z∈frontier (patch (trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x))))
    (him : 0 < z.im) :
    RegularC1FrontierAt (patch (trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x))) z := by
  let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
  have g := newCenter_goodProfile x hx
  let t := Complex.arg z
  have ha : t∈Ioo (0:ℝ) Real.pi := by
    refine ⟨?_,Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')⟩
    by_contra! hn
    have he : Complex.arg z = 0 := le_antisymm hn (Complex.arg_nonneg_iff.mpr him.le)
    have hs := Complex.sin_arg z
    rw [he,Real.sin_zero] at hs
    have hzn : z ≠ 0 := by intro h; rw [h,Complex.zero_im] at him; exact (lt_irrefl _ him)
    exact (div_pos him (norm_pos_iff.mpr hzn)).ne' hs.symm
  have hzrep := quadrantParam_reconstruct g.continuous hf ha
  have hr := rootQuadrantParam_regular x hx hz A hA ha
  have hOpen : ∀ᶠ s in 𝓝 t, s ∈ Ioo (0:ℝ) Real.pi := IsOpen.mem_nhds isOpen_Ioo ha
  refine ⟨quadrantBoundaryParam G,t,hzrep,hr.1,hr.2,?_,?_⟩
  · exact hOpen.mono (fun s hs => quadrantParam_frontier g.continuous hs)
  · intro U hU
    have hCont : ContinuousAt Complex.arg z := Complex.continuousAt_arg (Or.inr him.ne')
    have hArg : Tendsto Complex.arg (𝓝 z) (𝓝 t) := hCont
    filter_upwards [hArg.eventually hU, hArg.eventually hOpen] with w hwU hwA hw
    exact ⟨Complex.arg w, hwU, quadrantParam_reconstruct g.continuous hw hwA⟩

#print axioms rootUpperFrontier_regular
end VortexM2

namespace VortexM2
open Set Filter
open scoped Topology

theorem frontier_real_axis_endpoints {G : ℝ → ℝ} (hG : Continuous G) (h0 : G 0 = 0)
    {z : ℂ} (hz : z∈frontier (patch G)) (hi : z.im = 0) : z = 1 ∨ z = -1 := by
  have hn : ‖z‖ = patchRadius G z := by rwa [patch_frontier_eq hG] at hz
  have hp : 0 < ‖z‖ := hn ▸ Real.exp_pos _
  have huv := direction_norm_one (norm_ne_zero_iff.mp hp.ne')
  have hi' : (direction z).im = 0 := by simp [direction,Complex.div_ofReal_im,hi]
  have he := Complex.normSq_eq_norm_sq (direction z)
  rw [huv,one_pow,Complex.normSq_apply,hi',zero_mul,add_zero] at he
  have hfact : ((direction z).re-1)*((direction z).re+1)=0 := by nlinarith
  have hep : direction z = 1 ∨ direction z = -1 := by
    rcases mul_eq_zero.mp hfact with hm | hm
    · left
      apply Complex.ext <;> simp [hi']
      linarith
    · right
      apply Complex.ext
      · simp; linarith
      · simp [hi']
  have hφ := (phase_zero_iff huv).2 hep
  have hn1 : ‖z‖ = 1 := by simpa [patchRadius,hφ,h0] using hn
  simpa [direction,hn1] using hep

theorem regularC1Frontier_conj {G : ℝ → ℝ} {z : ℂ}
    (h : RegularC1FrontierAt (patch G) z) :
    RegularC1FrontierAt (patch G) (Complex.conjLIE z) := by
  obtain ⟨γ,t,ht,hγ,hd,hfront,hcover⟩ := h
  let c := Complex.conjLIE
  have hs (w : ℂ) : c w ∈ frontier (patch G) ↔ w ∈ frontier (patch G) :=
    invariant_frontier c (patch_conj G) w
  have hinv (w : ℂ) : c (c w) = w := by simp [c]
  have hc : ContDiff ℝ 1 c := c.toContinuousLinearEquiv.contDiff
  refine ⟨c ∘ γ,t,congrArg c ht,hc.contDiffAt.comp t hγ,?_,?_,?_⟩
  · have hh := (c.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := γ t)).comp_hasDerivAt t
      ((hγ.differentiableAt (by norm_num)).hasDerivAt)
    have hh' : HasDerivAt (c ∘ γ) (c (deriv γ t)) t := hh
    rw [hh'.deriv]
    exact fun he => hd (c.injective (he.trans c.map_zero.symm))
  · exact hfront.mono (fun s hs' => (hs (γ s)).2 hs')
  · intro U hU
    have hh : Tendsto c (𝓝 (c z)) (𝓝 z) := by
      have hc' := c.continuous.continuousAt (x:=c z)
      change Tendsto c (𝓝 (c z)) (𝓝 (c (c z))) at hc'
      rwa [hinv] at hc' 
    filter_upwards [hh.eventually (hcover U hU)] with w hw hwF
    obtain ⟨s,hsU,hsEq⟩ := hw ((hs w).2 hwF)
    exact ⟨s,hsU,by change c (γ s) = w; rw [hsEq,hinv]⟩

theorem rootFrontier_regular_off_two_corners
    (x : WeightedBanach) (hx : x∈newCenter_domain) (hz : newCenter_residualExtension x = 0)
    (A : WeightedBanach →L[ℝ] WeightedBanach)
    (hA : ‖newtonDerivative A (newCenter_derivativeExtension x)‖ ≤ contractionCap)
    {z : ℂ} (h1 : z ≠ 1) (h2 : z ≠ -1) :
    let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
    z∈frontier (patch G) → RegularC1FrontierAt (patch G) z := by
  dsimp only
  intro hf
  let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
  have hc := (newCenter_goodProfile x hx).continuous
  have hxn : ‖(weightedBanachEquiv x).1‖ ≤ 1/200000000 := hx
  have h0 : G 0 = 0 := (clamped_new_center_margin (weightedBanachEquiv x) hxn).1
  rcases lt_trichotomy 0 z.im with hp | he | hn
  · exact rootUpperFrontier_regular x hx hz A hA hf hp
  · exact False.elim ((frontier_real_axis_endpoints hc h0 hf he.symm).elim h1 h2)
  · have hfc := (invariant_frontier Complex.conjLIE (patch_conj G) z).2 hf
    have hic : 0 < (Complex.conjLIE z).im := by simp; linarith
    have hh := regularC1Frontier_conj (rootUpperFrontier_regular x hx hz A hA hfc hic)
    simpa only [Complex.conjLIE_apply,starRingEnd_self_apply] using hh

#print axioms rootFrontier_regular_off_two_corners
end VortexM2
