import VortexM2.DozenBound

open Set MeasureTheory
namespace VortexM2.Dozen
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ}

def Cost : Prop := ∀ i : Id, (∫ s, |q i s| ∂phaseMeasure) ≤ 268/125

theorem recover (e : oldMultiplierAbs) (hc : Cost) (hb : Bound) : Rank.Mass R 3 := by
  intro x
  have he : Integrable (correction.error R x) phaseMeasure :=
    ((old_valid x).add (blend_int e x)).congr ((blend_eq e x).mono fun _ hs => hs.symm)
  have hh : ∀ᵐ s ∂phaseMeasure, |R x s| ≤ |correction.error R x s| + |blend x s| := by
    filter_upwards [blend_eq e x] with s hs
    have h := abs_sub (correction.error R x s) (blend x s)
    rwa [show correction.error R x s - blend x s = R x s by rw [hs,add_sub_cancel_right]] at h
  have hi := (blend_int e x).abs
  refine (integral_mono_ae (old_valid x).abs (he.abs.add'' hi) hh).trans ?_
  rw [integral_add he.abs hi]
  exact (add_le_add (error_bound e hb x)
    (convex (by norm_num : (0:ℝ) ≤ 268/125) (q_int e) hc x)).trans (by norm_num)

theorem rows (h : Ceiling.Exterior) (hs : Size) (hc : Cost) (hb : Bound) : Rank.TwoRows :=
  rows_of_mass h hs hb (recover (multiplier h) hc hb)

theorem two (h : Ceiling.Exterior) (hs : Size) (hc : Cost) (hb : Bound)
    (hr : ‖newCenter_residualExtension 0‖ ≤ residualCap) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch 2 G Ω := by
  have e := (rows h hs hc hb).full
  exact solve_two (multiplier e.lower) e.mass e.bound hr

#print axioms recover
#print axioms two

end
end VortexM2.Dozen
