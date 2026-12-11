import VortexM2.SignedRegularizedOrbit

open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2

theorem continuous_subgraph_integral {G : ℝ → ℝ} (hG : Continuous G)
    {f : ℝ×ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun s => ∫ y in (0:ℝ)..G s, f (s,y)) := by
  let F (s u : ℝ) := G s*f (s,u*G s)
  have hc : Continuous (Function.uncurry F) := by
    change Continuous (fun p : ℝ×ℝ => F p.1 p.2)
    unfold F
    fun_prop
  have hi := continuous_parametric_integral_of_continuous (μ:=volume) hc
    (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  have heq (s : ℝ) : (∫ u in Icc (0:ℝ) 1, F s u) = ∫ y in (0:ℝ)..G s, f (s,y) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
      (by norm_num : (0:ℝ)≤1)]
    simp only [F,intervalIntegral.integral_const_mul]
    simpa only [smul_eq_mul,zero_mul,one_mul] using
      (intervalIntegral.smul_integral_comp_mul_right (fun y => f (s,y))
        (a:=(0:ℝ)) (b:=1) (G s))
  exact hi.congr heq

theorem centerZ_continuousOn_closed : ContinuousOn centerZ (Icc (0:ℝ) Real.pi) := by
  intro x hx
  rcases hx.1.eq_or_lt with he | hp
  · subst x
    have h : ContinuousWithinAt centerZ (Ioi 0) 0 := by
      simpa only [ContinuousWithinAt,centerZ,if_pos rfl] using centerZ_tendsto_right
    apply h.insert.mono
    intro y hy
    rcases hy.1.eq_or_lt with he | hp
    · exact Or.inl he.symm
    · exact Or.inr hp
  · exact (centerZ_deriv hp hx.2).continuousAt.continuousWithinAt

theorem initial_profile_deriv_eq_mono {s : ℝ} (hs : s∈Ioo (0:ℝ) Real.pi) :
    deriv initialNewtonProfile s = (1-s/Real.pi)*monoExpr newCoefficients (centerZ s) := by
  have heq : initialNewtonProfile =ᶠ[𝓝 s] newCenter := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioo hs] with y hy
    have hy' : y∈Icc (0:ℝ) Real.pi := ⟨hy.1.le,hy.2.le⟩
    change clampedCandidate newCoefficients y + extendedPerturbation
      (weightedBanachEquiv (0 : WeightedBanach)) y = newCenter y
    rw [show clampedCandidate newCoefficients y = newCenter y from
      clampedCandidate_matches newCoefficients (⟨y,hy'⟩ : PhaseInterval)]
    simp [extendedPerturbation,weightedBanachEquiv]
  have hh := candidateProfile_deriv_of_polynomial hs.1 hs.2.le
    (centerPolynomial_hasDerivAt newCoefficients (centerZ s))
  change HasDerivAt newCenter _ s at hh
  rw [(hh.congr_of_eventuallyEq heq).deriv,monoExpr_eq,
    (centerPolynomial_hasDerivAt newCoefficients (centerZ s)).deriv]

theorem initial_profile_derivExt_continuousOn :
    ContinuousOn (fun s => (1-s/Real.pi)*monoExpr newCoefficients (centerZ s)) (Icc 0 Real.pi) := by
  have hm : Continuous (monoExpr newCoefficients) := by
    have hf := (centerPolynomial_contDiff_one newCoefficients).continuous
    have hp := (centerPolynomial_contDiff_one newCoefficients).continuous_deriv (by norm_num)
    rw [show monoExpr newCoefficients = fun z => 1-z*centerPolynomial newCoefficients z-
      z^2*(centerPolynomial newCoefficients z+z*deriv (centerPolynomial newCoefficients) z)
      from funext (monoExpr_eq _)]
    fun_prop
  exact ((continuous_const.sub (continuous_id.div_const _)).continuousOn).mul
    (hm.comp_continuousOn centerZ_continuousOn_closed)

#print axioms continuous_subgraph_integral
#print axioms initial_profile_derivExt_continuousOn
end VortexM2
