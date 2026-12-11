import VortexM2.CertifiedNewtonInterface
import VortexM2.PatchWeakEuler
import VortexM2.CornerChart
import VortexM2.AngularSpeed

open Set Filter
open scoped Topology
namespace VortexM2

/-- Geometric and weak-PDE conclusions of the actual Newton certificate.
    The numerical hypotheses of `newCenter_weakPatch_of_numeric_caps`
    must still be proved. No smoothness away from the corners is asserted here. -/
structure CertifiedTwofoldWeakPatch (G : ℝ → ℝ) : Prop where
  open_patch : IsOpen (patch G)
  unit_ball : patch G ⊆ Metric.ball 0 1
  exact_symmetry : ∀ a, HasRotation (patch G) a ↔ a = 1 ∨ a = -1
  speed : 0 < angularVelocity G ∧ angularVelocity G < 1/2
  weak_equation : IsRotatingEulerWeak (patch G) (angularVelocity G)
  corner_interior : ∀ a b : ℝ, a + |b| < 0 →
    ∀ᶠ t : ℝ in 𝓝[>] 0, polarRay a b t ∈ patch G
  corner_exterior : ∀ a b : ℝ, 0 < a + |b| →
    ∀ᶠ t : ℝ in 𝓝[>] 0, polarRay a b t ∉ patch G

theorem newCenter_weakPatch_of_numeric_caps
    (A : WeightedBanach →L[ℝ] WeightedBanach) (hA : Function.Injective A)
    (hδ : ‖A (newCenter_residualExtension 0)‖ ≤ preconditionerCap*residualCap)
    (hcap : ∀ x∈newCenter_domain, ‖newtonDerivative A (newCenter_derivativeExtension x)‖ ≤ contractionCap) :
    ∃ x∈newCenter_domain,
      CertifiedTwofoldWeakPatch
        (trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)) := by
  obtain ⟨x,hx,hroot⟩ := newCenter_unnormalized_root_of_numeric_caps A hA hδ hcap
  let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
  have hxnorm : ‖x‖ ≤ radius := hx
  have hxnorm' : ‖(weightedBanachEquiv x).1‖ ≤ 1/200000000 := hxnorm
  obtain ⟨hz,hd,hp⟩ := clamped_new_center_margin (weightedBanachEquiv x) hxnorm'
  have hgood := newCenter_goodProfile x hxnorm
  have hb := patch_subset_unit_ball hz hp
  have hnn (s : ℝ) (hs : s ∈ Icc (0 : ℝ) Real.pi) : 0 ≤ G s := by
    rcases eq_or_lt_of_le hs.1 with he | ht
    · rw [← he]; change 0 ≤ trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x) 0; rw [hz]
    · exact (hp s ht hs.2).le
  have hr (d : ℝ) (h : d∈Ioc (0 : ℝ) Real.pi) : unnormalizedResidual G d (G d) = 0 :=
    hroot ⟨d, h.1.le, h.2⟩ h.1
  refine ⟨x,hx,patch_isOpen hgood.continuous,hb,patch_exact_twofold hgood.continuous hz hp,?_,
    patch_weakEuler_of_residual_root hgood.continuous hnn hz hgood.nonnegCap hgood.cap hb hr,
    fun _ _ ha => corner_ray_interior hz hd ha,
    fun _ _ ha => corner_ray_exterior hz hd ha⟩
  exact angularVelocity_of_bounded_cone hgood.continuous.measurable (by norm_num : (0 : ℝ) ≤ 5)
    hgood.nonnegCap (fun s hs => hp s hs.1 hs.2) hgood.cone hgood.cap

#print axioms newCenter_weakPatch_of_numeric_caps
end VortexM2
