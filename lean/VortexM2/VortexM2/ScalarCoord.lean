import VortexM2.HatAverages
import VortexM2.InitialProfileIncreasing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

open Set MeasureTheory Filter
namespace VortexM2.Scalar
open FiniteCert HatMesh
noncomputable section
variable {g : HatMesh} {k : ℕ} {s u x y : ℝ} {d : Data} {w : Array ℤ}

/-- Jacobian of the compact coordinate, used on the open source interval. -/
def jac (s : ℝ) :=
  2 * (1 / Real.sqrt (1-(Real.sqrt (centerZ s))^2) *
    (((1-s/Real.pi)/centerA s * centerZ s^2)/(2*Real.sqrt (centerZ s)))) / Real.pi

theorem coord (hs : s ∈ Ioo 0 Real.pi) :
    HasDerivAt hatCoord (jac s) s ∧ 0 < jac s := by
  have h0 := (centerZ_range hs.1 hs.2.le).1
  have h1 := centerZ_lt_one_interior hs.1 hs.2
  have hp := Real.sqrt_pos.mpr h0
  have hu : Real.sqrt (centerZ s) < 1 := by
    nlinarith only [Real.sq_sqrt h0.le,h1]
  have hq : 0 < 1-(Real.sqrt (centerZ s))^2 := by rw [Real.sq_sqrt h0.le]; linarith
  have hb : 0 < 1-s/Real.pi := sub_pos.mpr ((div_lt_one Real.pi_pos).mpr hs.2)
  have ha : 0 < centerA s :=
    mul_pos hs.1 (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith [hs.2,Real.pi_pos])))
  constructor
  · have he := (Real.hasDerivAt_arcsin (by linarith only [hp]) hu.ne).comp s
      ((centerZ_deriv hs.1 hs.2.le).sqrt h0.ne')
    exact (he.const_mul 2).div_const Real.pi
  unfold jac
  positivity

theorem monotone : StrictMonoOn hatCoord (Icc 0 Real.pi) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hatCoord_continuous
  intro s hs
  rw [interior_Icc] at hs
  rw [(coord hs).1.deriv]
  exact (coord hs).2

theorem recover (hs : s ∈ Icc 0 Real.pi) :
    phaseOf (hatCoord s) = clampPhase s := by
  rw [show clampPhase s = ⟨s,hs⟩ from clampPhase_at_interval ⟨s,hs⟩]
  exact Subtype.ext (monotone.injOn (phaseOf _).2 hs (phaseOf_eq (hatCoord_range s)))

theorem open_coord (hu : u ∈ Ioo (0:ℝ) 1) :
    (phaseOf u : ℝ) ∈ Ioo 0 Real.pi := by
  have he := phaseOf_eq (Ioo_subset_Icc_self hu)
  have h := (phaseOf u).2
  constructor
  · exact lt_of_le_of_ne h.1 (fun hh => by rw [← hh,hatCoord_zero] at he; exact hu.1.ne he)
  exact lt_of_le_of_ne h.2 (fun hh => by rw [hh,hatCoord_pi] at he; exact hu.2.ne he.symm)

end
end VortexM2.Scalar
