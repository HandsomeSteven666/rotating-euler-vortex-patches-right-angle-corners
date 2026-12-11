import VortexM2.RatObservation
import VortexM2.RatLogScaled

namespace VortexM2
open RatInterval

def sourceNGrid (i : Fin 32) : RatInterval :=
  subGrid 96 (coshGrid 96 64 (firstSourceProfileGrid i)) (cosGrid 96 64 (firstSourceNodeGrid i))

def sourceHeightDiffGrid (i : Fin 32) : RatInterval :=
  subGrid 96 firstObservationProfileGrid (firstSourceProfileGrid i)

def sourcePhaseDiffGrid (i : Fin 32) : RatInterval :=
  subGrid 96 (firstSourceNodeGrid i) firstObservationGrid

def sourceDGrid (i : Fin 32) : RatInterval :=
  subGrid 96 (coshGrid 96 64 (sourceHeightDiffGrid i)) (cosGrid 96 64 (sourcePhaseDiffGrid i))

noncomputable def sourceN (i : Fin 32) : ℝ :=
  kernelN (firstSourceNode i) (initialNewtonProfile (firstSourceNode i))

noncomputable def sourceD (i : Fin 32) : ℝ :=
  kernelDminus firstObservationPoint (initialNewtonProfile firstObservationPoint)
    (firstSourceNode i) (initialNewtonProfile (firstSourceNode i))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem sourceNGrid_zero_sound : (sourceNGrid 0).Encloses (sourceN 0) := by
  apply encloses_subGrid
  · apply coshGrid_sound 96 64 firstSourceProfile_zero_sound
    all_goals decide +kernel
  · apply cosGrid_sound 96 64 (firstSourceNodeGrid_sound 0)
    decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem sourceDGrid_zero_sound : (sourceDGrid 0).Encloses (sourceD 0) := by
  apply encloses_subGrid
  · apply coshGrid_sound 96 64
       (encloses_subGrid firstObservationProfileGrid_sound firstSourceProfile_zero_sound 96)
    all_goals decide +kernel
  · apply cosGrid_sound 96 64
       (encloses_subGrid (firstSourceNodeGrid_sound 0) firstObservationGrid_sound 96)
    decide +kernel

def nodeLogRatioInputGrid (i : Fin 32) : RatInterval := divGrid 96 (sourceNGrid i) (sourceDGrid i)
def nodeLogRatioGrid (i : Fin 32) : RatInterval := logScaledGrid 96 82 (nodeLogRatioInputGrid i) 2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem nodeLogRatioGrid_zero_sound :
    (nodeLogRatioGrid 0).Encloses (Real.log (sourceN 0)-Real.log (sourceD 0)) := by
  have hN : 0 < (sourceNGrid 0).lo := by decide +kernel
  have hD : 0 < (sourceDGrid 0).lo := by decide +kernel
  have hN' : 0 < sourceN 0 :=
    (show 0<((sourceNGrid 0).lo:ℝ) by exact_mod_cast hN).trans_le sourceNGrid_zero_sound.1
  have hD' : 0 < sourceD 0 :=
    (show 0<((sourceDGrid 0).lo:ℝ) by exact_mod_cast hD).trans_le sourceDGrid_zero_sound.1
  rw [← Real.log_div hN'.ne' hD'.ne']
  apply logScaledGrid_sound 96 82 (encloses_divGrid hD sourceNGrid_zero_sound sourceDGrid_zero_sound 96)
    (div_pos hN' hD') 2
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem nodeLogRatioGrid_zero_range :
    (150549132/10^8:ℚ) ≤ (nodeLogRatioGrid 0).lo ∧
      (nodeLogRatioGrid 0).hi ≤ 150549133/10^8 := by decide +kernel

theorem nodeLogRatioGrid_zero_value :
    (150549132/10^8:ℝ) ≤ Real.log (sourceN 0)-Real.log (sourceD 0) ∧
      Real.log (sourceN 0)-Real.log (sourceD 0) ≤ 150549133/10^8 := by
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr nodeLogRatioGrid_zero_range.1
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr nodeLogRatioGrid_zero_range.2
  push_cast at h₁ h₂
  exact ⟨h₁.trans nodeLogRatioGrid_zero_sound.1,nodeLogRatioGrid_zero_sound.2.trans h₂⟩

#print axioms nodeLogRatioGrid_zero_value
end VortexM2
