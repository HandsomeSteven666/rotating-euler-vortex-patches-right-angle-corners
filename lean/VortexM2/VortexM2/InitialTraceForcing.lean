import VortexM2.InitialProfileIncreasing
import VortexM2.BoundaryBalance

namespace VortexM2
open Set Filter
open scoped Topology

theorem initial_profile_hasDeriv {d : ℝ} (hd : 0<d) (hπ : d<Real.pi) :
    HasDerivAt initialNewtonProfile (deriv initialNewtonProfile d) d := by
  have hEq : initialNewtonProfile =ᶠ[𝓝 d] newCenter := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioo ⟨hd,hπ⟩] with y hy
    have hd' : y∈Icc (0:ℝ) Real.pi := ⟨hy.1.le,hy.2.le⟩
    change clampedCandidate newCoefficients y + extendedPerturbation
      (weightedBanachEquiv (0:WeightedBanach)) y = newCenter y
    rw [show clampedCandidate newCoefficients y = newCenter y from
      clampedCandidate_matches newCoefficients (⟨y,hd'⟩ : PhaseInterval)]
    simp [extendedPerturbation,weightedBanachEquiv]
  have h := candidateProfile_deriv_of_polynomial hd hπ.le
    (centerPolynomial_hasDerivAt newCoefficients (centerZ d))
  change HasDerivAt newCenter _ d at h
  have h' := h.congr_of_eventuallyEq hEq
  simpa only [h'.deriv] using h'

noncomputable def initialTraceForcing (d : ℝ) : ℝ :=
  fderiv ℝ (polarStreamResidual initialNewtonProfile) (d,initialNewtonProfile d) (1,0) -
    deriv initialNewtonProfile d * boundaryMultiplier initialNewtonProfile d (initialNewtonProfile d)

theorem initial_trace_forcing_identity {d : ℝ} (hd : 0<d) (hπ : d<Real.pi) :
    HasDerivAt initialNewtonTrace
      (initialTraceForcing d-deriv initialNewtonProfile d*initialNewtonTrace d) d := by
  let G := initialNewtonProfile
  let F := polarStreamResidual G
  let t := G d
  have hzero : ‖(0:WeightedBanach)‖ ≤ radius := by simp [radius]
  have g := newCenter_goodProfile 0 hzero
  obtain ⟨h0,_,hp⟩ := clamped_new_center_margin (weightedBanachEquiv (0 : WeightedBanach)) (by exact hzero)
  have hB := Metric.isBounded_ball.subset (patch_subset_unit_ball h0 hp)
  have hGnonneg (s : ℝ) (hs : s∈Icc (0:ℝ) Real.pi) : 0 ≤ G s := by
    rcases eq_or_lt_of_le hs.1 with he | ht
    · rw [← he]
      change 0 ≤ trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv 0) 0
      rw [h0]
    · exact g.nonneg s ⟨ht,hs.2⟩
  have ht : 0 < t := hp d hd hπ.le
  have hF : HasFDerivAt F (fderiv ℝ F (d,t)) (d,t) :=
    ((polarStreamResidual_contDiff_one g.continuous hB).differentiable (by norm_num) (d,t)).hasFDerivAt
  have hLine := (hasDerivAt_const (x:=t) d).prodMk (hasDerivAt_id t)
  have hV : HasDerivAt (fun y => F (d,y)) (fderiv ℝ F (d,t) (0,1)) t := by
    simpa only [id] using HasFDerivAt.comp_hasDerivAt t hF hLine
  have hV' := unnormalizedResidual_height_deriv_balanced g.continuous.measurable
    ⟨hd.le,hπ.le⟩ ht g.nonnegCap (by norm_num : (0:ℝ)≤5) g.nonneg g.cap g.cone
  have hEq : (fun y => F (d,y)) =ᶠ[𝓝 t] unnormalizedResidual G d := by
    filter_upwards [Ioi_mem_nhds ht] with y hy
    exact polarStreamResidual_eq g.continuous hGnonneg g.nonnegCap g.cap
      ⟨hd.le,hπ.le⟩ hy.le
  have hCalc : fderiv ℝ F (d,t) (0,1) =
      -boundaryMultiplier G d t - initialNewtonTrace d := by
    rw [← hV.deriv, (hV'.congr_of_eventuallyEq hEq).deriv, initialNewtonTrace_eq ⟨hd.le,hπ.le⟩]
  have hTrace := HasFDerivAt.comp_hasDerivAt d hF ((hasDerivAt_id d).prodMk (initial_profile_hasDeriv hd hπ))
  have hvect : ((1:ℝ),deriv G d) = (1,0) + deriv G d • ((0:ℝ),(1:ℝ)) := by
    ext <;> simp
  change HasDerivAt initialNewtonTrace (fderiv ℝ F (d,t) (1,deriv G d)) d at hTrace
  rw [hvect, map_add, map_smul, hCalc] at hTrace
  convert hTrace using 1
  change fderiv ℝ F (d,t) (1,0) - deriv G d*boundaryMultiplier G d t - deriv G d*initialNewtonTrace d = _
  simp only [smul_eq_mul]
  ring


theorem initial_residual_bound_of_forcing_and_corner
    {d0 : ℝ} (hd0 : 0 < d0)
    (hC : ∀ d∈Ioo d0 Real.pi, |initialTraceForcing d/(d*endpointWeight d)| ≤ residualCap)
    (hEnd : ∀ d∈Ioc 0 d0, |initialNewtonTrace d/(d^2*endpointWeight d)| ≤ residualCap) :
    ‖newCenter_residualExtension 0‖ ≤ residualCap := by
  apply initial_residual_bound_of_trace_inputs hd0
    (C := initialTraceForcing) (Gp := deriv initialNewtonProfile)
  · intro d hd
    exact initial_trace_forcing_identity (hd0.trans hd.1) hd.2
  · intro d hd
    exact initial_profile_deriv_nonneg (hd0.trans hd.1) hd.2
  · exact hC
  · exact hEnd

#print axioms initial_trace_forcing_identity
#print axioms initial_residual_bound_of_forcing_and_corner
end VortexM2
