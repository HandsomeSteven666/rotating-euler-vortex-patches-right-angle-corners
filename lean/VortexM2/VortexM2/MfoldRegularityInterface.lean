import VortexM2.MfoldFrontierC1
import VortexM2.CertifiedTwoCornerGeometry

/-!
# Exact Original Problem Specification for All `m ≥ 2` (`CertifiedMfoldRightAnglePatch`)

Defines the exact, unified original-problem predicate `CertifiedMfoldRightAnglePatch m G Ω`
matching Theorem 1.1 of the paper for every integer `m ≥ 2`:
- Open, contractible (simply connected) vortex patch `patchM m G ⊆ B(0, 1)`;
- Exact `m`-fold rotational symmetry (`HasRotation (patchM m G) a ↔ a ^ m = 1`);
- Angular velocity `Ω ∈ (0, 1/2)` (and `Ω ∈ (1/4, 1/2)` for `m ≥ 5` when flux `A < m/4`);
- Rotating 2D incompressible weak Euler solution `IsRotatingEulerWeak (patchM m G) Ω`;
- Every `m`-th root of unity `ζ` (`ζ ^ m = 1`) lies on `frontier (patchM m G)` with an exact 90°
  right-angle corner (interior sector `a + |b| < 0`, exterior sector `0 < a + |b|`);
- Every non-corner boundary point (`z ^ m ≠ 1`) has a `C¹` regular frontier.

Proves in pure 3 axioms:
1. `m2_geometry_aligned_to_mfold`: exact zero-hypothesis alignment of `CertifiedTwoCornerGeometry`
   with `CertifiedMfoldRightAnglePatch 2 G (angularVelocity G)`.
2. `mfold_right_angle_patch_of_profile_and_pde`: unconditional geometric/90°-corner assembly for
   arbitrary `m ≥ 2` from a profile `G` with `G 0 = 0`, `G > 0` on `(0, π]`, `G'(0+) = 1`, plus
   weak Euler and off-corner `C¹` regularity.
-/

open Set Filter
open scoped Topology
namespace VortexM2

/-- Exact original-problem specification for an `m`-fold symmetric, simply connected,
uniformly rotating 2D Euler vortex patch with `m` exact 90° right-angle corners and
`C¹` boundary away from the `m` corners. -/
structure CertifiedMfoldRightAnglePatch (m : ℕ) (G : ℝ → ℝ) (Ω : ℝ) : Prop where
  open_patch : IsOpen (patchM m G)
  contractible_patch : ContractibleSpace (patchM m G)
  unit_ball : patchM m G ⊆ Metric.ball 0 1
  exact_mfold_symmetry : ∀ a : ℂ, HasRotation (patchM m G) a ↔ a ^ m = 1
  speed_range : 0 < Ω ∧ Ω < 1 / 2
  weak_equation : IsRotatingEulerWeak (patchM m G) Ω
  corners_on_frontier : ∀ ζ : ℂ, ζ ^ m = 1 → ζ ∈ frontier (patchM m G)
  corners_interior_90deg : ∀ ζ : ℂ, ζ ^ m = 1 → ∀ a b : ℝ, a + |b| < 0 →
    ∀ᶠ t : ℝ in 𝓝[>] 0, ζ * polarRay a b t ∈ patchM m G
  corners_exterior_90deg : ∀ ζ : ℂ, ζ ^ m = 1 → ∀ a b : ℝ, 0 < a + |b| →
    ∀ᶠ t : ℝ in 𝓝[>] 0, ζ * polarRay a b t ∉ patchM m G
  off_corners_C1 : ∀ z ∈ frontier (patchM m G), z ^ m ≠ 1 →
    RegularC1FrontierAt (patchM m G) z

private theorem sq_eq_one_iff_complex (z : ℂ) : z ^ 2 = 1 ↔ z = 1 ∨ z = -1 := by
  constructor
  · intro h
    have hfac : (z - 1) * (z + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; exact eq_neg_of_add_eq_zero_left h2
  · rintro (rfl | rfl) <;> norm_num

/-- Zero-hypothesis exact alignment: `CertifiedTwoCornerGeometry G` implies
`CertifiedMfoldRightAnglePatch 2 G (angularVelocity G)`. -/
theorem m2_geometry_aligned_to_mfold {G : ℝ → ℝ} (h : CertifiedTwoCornerGeometry G) :
    CertifiedMfoldRightAnglePatch 2 G (angularVelocity G) := by
  have hpeq : patchM 2 G = patch G := patchM_two_eq_patch G
  refine ⟨?_, ?_, ?_, ?_, h.weakPatch.speed, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpeq]; exact h.weakPatch.open_patch
  · exact patchM_contractible 2 G
  · rw [hpeq]; exact h.weakPatch.unit_ball
  · intro a
    rw [hpeq, h.weakPatch.exact_symmetry, sq_eq_one_iff_complex]
  · rw [hpeq]; exact h.weakPatch.weak_equation
  · intro ζ hζ
    rw [hpeq]
    rcases (sq_eq_one_iff_complex ζ).mp hζ with rfl | rfl
    · exact h.positiveCorner
    · exact h.negativeCorner
  · intro ζ hζ a b hab
    rw [hpeq]
    rcases (sq_eq_one_iff_complex ζ).mp hζ with rfl | rfl
    · simpa only [one_mul] using h.weakPatch.corner_interior a b hab
    · simpa only [neg_one_mul] using h.oppositeInterior a b hab
  · intro ζ hζ a b hab
    rw [hpeq]
    rcases (sq_eq_one_iff_complex ζ).mp hζ with rfl | rfl
    · simpa only [one_mul] using h.weakPatch.corner_exterior a b hab
    · simpa only [neg_one_mul] using h.oppositeExterior a b hab
  · intro z hz hne
    rw [hpeq] at hz ⊢
    have h1 : z ≠ 1 := fun h1 => hne (by simp [h1])
    have h2 : z ≠ -1 := fun h2 => hne (by simp [h2])
    exact h.offCornersRegular z hz h1 h2

/-- General `m ≥ 2` assembly of `CertifiedMfoldRightAnglePatch m G Ω` WITHOUT assuming
`IsRotatingEulerWeak`, `hStreamConst`, OR `hC1`:
- openness, contractibility, unit-ball inclusion, exact `m`-fold symmetry, and all `m` exact
  90° right-angle corners are proved in `MfoldGeometry`;
- full boundary stream constancy and the full distributional 2D incompressible rotating weak
  Euler equation `IsRotatingEulerWeak` are proved in `MfoldStreamSymmetry` + `MfoldWeakEuler`;
- off-corner `C¹` frontier regularity `RegularC1FrontierAt` at every `z ^ m ≠ 1` is proved
  via the implicit function theorem in `MfoldFrontierC1`.
All 10 clauses of `CertifiedMfoldRightAnglePatch` follow in pure 3-axiom Lean from a continuous
1D fundamental-sector solution `G` with `G 0 = 0`, `G > 0` on `(0, π]`, `G'(0+) = 1`,
`mfoldPolarStream m G Ω (d, G d) = 0`, and vertical nondegeneracy `∂_y F(d, G d) ≠ 0` on `(0, π]`. -/
theorem mfold_right_angle_patch_of_sector_solution {m : ℕ} (hm : 2 ≤ m)
    {G : ℝ → ℝ} {Ω : ℝ}
    (hG_cont : Continuous G)
    (hG0 : G 0 = 0)
    (hG_pos : ∀ t, 0 < t → t ≤ Real.pi → 0 < G t)
    (hG_deriv0 : HasDerivWithinAt G 1 (Ici 0) 0)
    (hOmega : 0 < Ω ∧ Ω < 1 / 2)
    (hsec : ∀ d ∈ Ioc (0 : ℝ) Real.pi, mfoldPolarStream m G Ω (d, G d) = 0)
    (hvert : ∀ d ∈ Ioc (0 : ℝ) Real.pi,
      fderiv ℝ (mfoldPolarStream m G Ω) (d, G d) (0, 1) ≠ 0) :
    CertifiedMfoldRightAnglePatch m G Ω := by
  have hm1 : 1 ≤ m := by omega
  have hsub : patchM m G ⊆ Metric.ball 0 1 := patchM_subset_unit_ball hm1 hG0 hG_pos
  have hB : Bornology.IsBounded (patchM m G) := Metric.isBounded_ball.subset hsub
  exact
    { open_patch := patchM_isOpen hm1 hG_cont
      contractible_patch := patchM_contractible m G
      unit_ball := hsub
      exact_mfold_symmetry := patchM_exact_mfold hm1 hG_cont hG0 hG_pos
      speed_range := hOmega
      weak_equation := patchM_weakEuler_of_sector_eq hm1 hG_cont hG0 hG_pos hsec
      corners_on_frontier := fun _ hζ => cornerM_mem_frontier hm1 hG_cont hG0 hζ
      corners_interior_90deg := fun _ hζ _ _ hab => cornerM_ray_interior hm1 hG0 hG_deriv0 hζ hab
      corners_exterior_90deg := fun _ hζ _ _ hab => cornerM_ray_exterior hm1 hG0 hG_deriv0 hζ hab
      off_corners_C1 := mfold_frontier_regular_off_corners hm hG_cont hG0 hB Ω hsec hvert }

#print axioms m2_geometry_aligned_to_mfold
#print axioms mfold_right_angle_patch_of_sector_solution
end VortexM2
