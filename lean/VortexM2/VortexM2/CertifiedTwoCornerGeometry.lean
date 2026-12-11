import VortexM2.CertifiedWeakPatch
import VortexM2.VerifiedFrontierC1

namespace VortexM2
open Set Filter
open scoped Topology

structure CertifiedTwoCornerGeometry (G : ℝ → ℝ) : Prop where
  weakPatch : CertifiedTwofoldWeakPatch G
  positiveCorner : (1 : ℂ) ∈ frontier (patch G)
  negativeCorner : (-1 : ℂ) ∈ frontier (patch G)
  oppositeInterior : ∀ a b : ℝ, a + |b| < 0 →
    ∀ᶠ t : ℝ in 𝓝[>] 0, -polarRay a b t ∈ patch G
  oppositeExterior : ∀ a b : ℝ, 0 < a + |b| →
    ∀ᶠ t : ℝ in 𝓝[>] 0, -polarRay a b t ∉ patch G
  offCornersRegular : ∀ z∈frontier (patch G), z ≠ 1 → z ≠ -1 →
    RegularC1FrontierAt (patch G) z

theorem newCenter_twoCornerGeometry_of_numeric_caps
    (A : WeightedBanach →L[ℝ] WeightedBanach) (hA : Function.Injective A)
    (hδ : ‖A (newCenter_residualExtension 0)‖ ≤ preconditionerCap*residualCap)
    (hcap : ∀ x∈newCenter_domain, ‖newtonDerivative A (newCenter_derivativeExtension x)‖ ≤ contractionCap) :
    ∃ x∈newCenter_domain, CertifiedTwoCornerGeometry
      (trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)) := by
  obtain ⟨x,⟨hx,hz⟩,_⟩ := newCenter_residualZeros_of_numeric_caps A hA hδ hcap
  let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
  have hx' : ‖(weightedBanachEquiv x).1‖ ≤ 1/200000000 := hx
  obtain ⟨hzero,hder,hpos⟩ := clamped_new_center_margin (weightedBanachEquiv x) hx'
  have hgood := newCenter_goodProfile x hx
  have hb := patch_subset_unit_ball hzero hpos
  have hnn (s : ℝ) (hs : s∈Icc (0:ℝ) Real.pi) : 0 ≤ G s := by
    rcases eq_or_lt_of_le hs.1 with he | ht
    · change 0 ≤ trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x) s
      rw [← he,hzero]
    · exact (hpos s ht hs.2).le
  have hr (d : ℝ) (h : d∈Ioc (0:ℝ) Real.pi) : unnormalizedResidual G d (G d) = 0 :=
    newCenter_residualExtension_zero_unnormalized x hx hz ⟨d,h.1.le,h.2⟩ h.1
  have hspeed := angularVelocity_of_bounded_cone hgood.continuous.measurable (by norm_num : (0:ℝ) ≤ 5)
    hgood.nonnegCap (fun s hs => hpos s hs.1 hs.2) hgood.cone hgood.cap
  have hp : (1:ℂ)∈frontier (patch G) := by
    have hh := boundaryPoint_frontier hgood.continuous (w:=1) (by simp)
    have he : boundaryPoint G 1 = 1 := by
      unfold boundaryPoint patchRadius
      rw [direction_unit (by simp : ‖(1:ℂ)‖ = 1)]
      have hp0 : phase (1:ℂ) = 0 := by simp [phase]
      rw [hp0]
      change ((Real.exp (-(trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x) 0)/2):ℂ)*1)=1
      simp [hzero]
    change boundaryPoint G 1 ∈ frontier (patch G) at hh
    rwa [he] at hh
  let E := unitComplexRotation (-1 : ℂ) (by simp)
  have hE (z : ℂ) : E z = -z := by change (-1:ℂ)*z = -z; rw [neg_one_mul]
  have hEp (z : ℂ) : E z∈patch G ↔ z∈patch G := by rw [hE,patch_central G z]
  have hm := (invariant_frontier E hEp 1).2 hp
  rw [hE] at hm
  refine ⟨x,hx,?_,hp,hm,fun _ _ h => opposite_corner_ray_interior hzero hder h,?_,?_⟩
  · exact ⟨patch_isOpen hgood.continuous,hb,patch_exact_twofold hgood.continuous hzero hpos,hspeed,
      patch_weakEuler_of_residual_root hgood.continuous hnn hzero hgood.nonnegCap hgood.cap hb hr,
      fun _ _ h => corner_ray_interior hzero hder h,fun _ _ h => corner_ray_exterior hzero hder h⟩
  · intro a b h
    exact (corner_ray_exterior hzero hder h).mono (fun t ht hz' =>
      ht ((patch_central G (polarRay a b t)).2 hz'))
  · intro z hf h1 h2
    exact rootFrontier_regular_off_two_corners x hx hz A (hcap x hx) h1 h2 hf

#print axioms newCenter_twoCornerGeometry_of_numeric_caps
end VortexM2
