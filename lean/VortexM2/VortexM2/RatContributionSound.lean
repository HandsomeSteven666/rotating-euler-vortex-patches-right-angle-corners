import VortexM2.RatActualTraceSound
import VortexM2.Gauss32WeightCompute

namespace VortexM2
open RatInterval

def gaussWeightGrid (i : Fin 32) : RatInterval :=
  ((point (gauss32WeightCompute i)).widen (1/10^19)).snap 96

theorem gaussWeightGrid_sound (i : Fin 32) : (gaussWeightGrid i).Encloses (gauss32Weight i) := by
  apply encloses_snap
  apply encloses_widen (encloses_point _)
  have h := gauss32WeightCompute_close i
  rw [abs_sub_comm] at h
  push_cast
  exact h

def firstSourceContributionGrid (i : Fin 32) : RatInterval :=
  mulGrid 96 (point (1/16384)) (mulGrid 96 (gaussWeightGrid i) (sourceTraceGrid i))

theorem firstSourceContribution_zero_sound :
    (firstSourceContributionGrid 0).Encloses ((1/16384:ℝ)* (gauss32Weight 0*
      realRegTrace firstObservationPoint (initialNewtonProfile firstObservationPoint)
        (deriv initialNewtonProfile firstObservationPoint) (firstSourceNode 0))) :=
  encloses_mulGrid (by simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    using encloses_point (1/16384))
    (encloses_mulGrid (gaussWeightGrid_sound 0) sourceTraceGrid_zero_sound 96) 96


#print axioms firstSourceContribution_zero_sound
end VortexM2
