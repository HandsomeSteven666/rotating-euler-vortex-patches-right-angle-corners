import VortexM2.RootProfileC1

namespace VortexM2
open Set Filter
open scoped Topology

noncomputable def seamProfile (G : ℝ → ℝ) (d : ℝ) : ℝ :=
  G (min d (2*Real.pi-d))

theorem polarStreamResidual_reflect {G : ℝ → ℝ} (hG : Continuous G) (d t : ℝ) :
    polarStreamResidual G (2*Real.pi-d,t) = polarStreamResidual G (d,t) := by
  let e := unitComplexRotation (-1 : ℂ) (by simp)
  have he (z : ℂ) : e z = -z := by rw [show e z = (-1:ℂ)*z from unitComplexRotation_apply _ _ _,
    neg_one_mul]
  have hep (z : ℂ) : e z ∈ patch G ↔ z ∈ patch G := by rw [he, patch_central G z]
  have hc (z : ℂ) : Complex.conjLIE z ∈ patch G ↔ z ∈ patch G := patch_conj G z
  have ht : expPolar (t/2) ((2*Real.pi-d)/2) = e (Complex.conjLIE (expPolar (t/2) (d/2))) := by
    rw [he,expPolar_conj_apply,show (2*Real.pi-d)/2 = Real.pi-d/2 by ring]
    unfold expPolar
    rw [← mul_neg]
    congr 1
    apply Complex.ext <;> simp [polarUnit,Real.cos_pi_sub,Real.sin_pi_sub]
  unfold polarStreamResidual
  rw [ht,correctedPatchStream_invariant hG e hep,correctedPatchStream_invariant hG Complex.conjLIE hc]

theorem rootProfile_seam_contDiffAt
    (x : WeightedBanach) (hx : x∈newCenter_domain) (hz : newCenter_residualExtension x = 0)
    (A : WeightedBanach →L[ℝ] WeightedBanach)
    (hA : ‖newtonDerivative A (newCenter_derivativeExtension x)‖ ≤ contractionCap) :
    ContDiffAt ℝ 1 (seamProfile (trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)))
      Real.pi := by
  let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
  have g := newCenter_goodProfile x hx
  have hxn : ‖(weightedBanachEquiv x).1‖ ≤ 1/200000000 := hx
  obtain ⟨hzero,_,hpos⟩ := clamped_new_center_margin (weightedBanachEquiv x) hxn
  have hG0 (s : ℝ) (hs : s∈Icc 0 Real.pi) : 0 ≤ G s := by
    rcases eq_or_lt_of_le hs.1 with he | ht
    · change 0 ≤ trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x) s
      rw [← he,hzero]
    · exact (hpos s ht hs.2).le
  have hB := Metric.isBounded_ball.subset (patch_subset_unit_ball hzero hpos)
  have hp : seamProfile G Real.pi = G Real.pi := by
    unfold seamProfile
    rw [show 2*Real.pi-Real.pi=Real.pi by ring,min_self]
  have hcont : Continuous (seamProfile G) :=
    g.continuous.comp (continuous_id.min (continuous_const.sub continuous_id))
  have hmain (q : ℝ) (hq : q∈Ioc (0:ℝ) Real.pi) :
      polarStreamResidual G (q,G q)=0 := by
    have hq' : q∈Icc (0:ℝ) Real.pi := ⟨hq.1.le,hq.2⟩
    rw [polarStreamResidual_eq g.continuous hG0 g.nonnegCap g.cap hq' (hG0 q hq')]
    exact newCenter_residualExtension_zero_unnormalized x hx hz ⟨q,hq'⟩ hq.1
  have hgraph : ∀ᶠ q : ℝ in 𝓝 Real.pi, polarStreamResidual G (q,seamProfile G q)=0 := by
    have hInt : Ioo (0:ℝ) (2*Real.pi) ∈ 𝓝 Real.pi :=
      IsOpen.mem_nhds isOpen_Ioo ⟨Real.pi_pos,by linarith [Real.pi_pos]⟩
    filter_upwards [hInt] with q hq
    by_cases hq' : q ≤ Real.pi
    · rw [seamProfile, min_eq_left (by linarith : q ≤ 2*Real.pi-q)]
      exact hmain q ⟨hq.1,hq'⟩
    · rw [seamProfile,min_eq_right (by linarith : 2*Real.pi-q ≤ q),
        ← polarStreamResidual_reflect g.continuous q]
      exact hmain _ ⟨by linarith [hq.2],by linarith [lt_of_not_ge hq']⟩
  apply scalarZeroGraph_contDiffAt (H := polarStreamResidual G) _
    hcont.continuousAt hgraph
  · rw [hp]
    exact rootPolarVertical_nonzero x hx hz A hA ⟨Real.pi,Real.pi_pos.le,le_rfl⟩ Real.pi_pos
  · rw [hp]
    exact (polarStreamResidual_contDiff_one g.continuous hB).contDiffAt

theorem seamProfile_deriv_zero {G : ℝ → ℝ} {v : ℝ}
    (h : HasDerivAt (seamProfile G) v Real.pi) : v=0 := by
  have ha : (2*Real.pi-Real.pi) = Real.pi := by ring
  have hi := (hasDerivAt_const (x:=Real.pi) (2*Real.pi)).sub (hasDerivAt_id Real.pi)
  have h' : HasDerivAt (seamProfile G) v ((fun d : ℝ => 2*Real.pi-d) Real.pi) :=
    by simpa only [ha] using h
  have hh := h'.comp Real.pi hi
  have hE : seamProfile G ∘ (fun d : ℝ => 2*Real.pi-d) = seamProfile G := by
    funext d
    change G (min (2*Real.pi-d) (2*Real.pi-(2*Real.pi-d))) = G (min d (2*Real.pi-d))
    rw [show 2*Real.pi-(2*Real.pi-d)=d by ring,min_comm]
  rw [hE] at hh
  have H := h.unique hh
  norm_num at H
  linarith

#print axioms seamProfile_deriv_zero
#print axioms polarStreamResidual_reflect
#print axioms rootProfile_seam_contDiffAt
end VortexM2
