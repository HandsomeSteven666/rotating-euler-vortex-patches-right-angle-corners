import VortexM2.CloverBands

open Filter Set
namespace VortexM2.Maple
noncomputable section
open Sector
open BoundaryLog
open Primitive (rad)
open Graded (place table)
open Clover (chord direction phase lead vertex Witness Packet)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open scoped Topology

def slope (P : ℝ → ℝ) (s : ℝ) :=
  (1-s/Real.pi)*(mellinQ P (centerZ s)-
    centerZ s^2*(P (centerZ s)+centerZ s*deriv P (centerZ s)))

theorem slope_pi (P : ℝ → ℝ) : slope P Real.pi = 0 := by
  rw [slope,div_self Real.pi_pos.ne',sub_self,zero_mul]

theorem candidate (c : List ℚ) (hs : s ∈ Ioc 0 Real.pi) :
    HasDerivAt (candidateProfile c) (slope (centerPolynomial c) s) s := by
  have hd := ((centerPolynomial_contDiff_one c).differentiable le_rfl (centerZ s)).hasDerivAt
  exact candidateProfile_deriv_of_polynomial hs.1 hs.2 hd

theorem clamp_zero (c : List ℚ) :
    HasDerivAt (clampedCandidate c) 0 Real.pi := by
  have hd := candidate c (show Real.pi ∈ Ioc 0 Real.pi from ⟨Real.pi_pos,le_rfl⟩)
  rw [slope_pi,hasDerivAt_iff_tendsto_slope] at hd
  rw [hasDerivAt_iff_tendsto_slope]
  have hv : Tendsto (fun x => ‖_root_.slope (candidateProfile c) Real.pi x‖)
      (𝓝[≠] Real.pi) (𝓝 0) := by simpa only [norm_zero] using hd.norm
  refine squeeze_zero_norm' ?_ hv
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds Real.pi_pos)] with x hx
    have hp : clampedCandidate c Real.pi = candidateProfile c Real.pi :=
      clampedCandidate_matches c (⟨Real.pi,Real.pi_pos.le,le_rfl⟩ : PhaseInterval)
    rw [slope_def_field,slope_def_field,hp]
    rcases le_total x Real.pi with hl|hl
    · have he : clampedCandidate c x = candidateProfile c x :=
        clampedCandidate_matches c (⟨x,le_of_lt hx,hl⟩ : PhaseInterval)
      rw [he]
    have he : clampedCandidate c x = candidateProfile c Real.pi := by
      simp [clampedCandidate,clampPhase,min_eq_left hl,max_eq_right Real.pi_pos.le]
    rw [he,sub_self,zero_div,norm_zero]
    exact norm_nonneg _

theorem graph (c : List ℚ) (hs : s ∈ Ioc 0 Real.pi) :
    HasDerivAt (Low.graph c 0) (slope (centerPolynomial c) s) s := by
  have he : Low.graph c 0 = clampedCandidate c := by
    funext x
    simp [Low.graph,trialProfile,extendedPerturbation,weightedBanachEquiv]
  rw [he]
  rcases hs.2.eq_or_lt with h|h
  · rw [h,slope_pi]
    exact clamp_zero c
  apply (candidate c hs).congr_of_eventuallyEq
  filter_upwards [IsOpen.mem_nhds isOpen_Ioo ⟨hs.1,h⟩] with x hx
  exact clampedCandidate_matches c (⟨x,hx.1.le,hx.2.le⟩ : PhaseInterval)

theorem slope2 (hs : s ∈ Ioc 0 Real.pi) :
    HasDerivAt initialNewtonProfile (slope Bridge.P2 s) s := graph newCoefficients hs
theorem slope3 (hs : s ∈ Ioc 0 Real.pi) :
    HasDerivAt Solo.F (slope Bridge.P3 s) s := graph Low.c3 hs

end
end VortexM2.Maple
