import VortexM2.RatActualNode
import VortexM2.RatChebMidpoint
import VortexM2.FirstRegularPanel

open Set
namespace VortexM2
open RatInterval

noncomputable def firstObservationPoint : ℝ := Real.pi*Real.exp (-1/10)
def firstObservationGrid : RatInterval :=
  mulGrid 96 RatInterval.pi (expGrid 96 48 (point (-1/10)))

theorem firstObservationGrid_sound : firstObservationGrid.Encloses firstObservationPoint := by
  apply encloses_mulGrid encloses_pi
  apply expGrid_sound 96 48
  · simpa only [Rat.cast_div,Rat.cast_neg,Rat.cast_one,Rat.cast_ofNat] using encloses_point (-1/10)
  · decide +kernel
  · decide +kernel

theorem firstObservationPoint_range : firstObservationPoint∈Ioo (0:ℝ) Real.pi := by
  constructor
  · exact mul_pos Real.pi_pos (Real.exp_pos _)
  · unfold firstObservationPoint
    have h : Real.exp (-1/10)<1 := by
      calc
        _ < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
        _ = _ := Real.exp_zero
    simpa only [mul_one] using mul_lt_mul_of_pos_left h Real.pi_pos

def NewCenterGridMid (b n : ℕ) (s : RatInterval) : RatInterval :=
  let z := centerZGrid b n s
  mulGrid b (centerAGrid b s) (subGrid b (point 1)
    (mulGrid b z (centerPolyMidpoint b z)))

theorem NewCenterGridMid_sound (b n : ℕ) {s : RatInterval} {x : ℝ} (hx : s.Encloses x)
    (hI : x∈Ioo (0:ℝ) Real.pi) (hp : 0<(twoPiGrid b).lo)
    (harg0 : 0<(centerArgGrid b s).lo) (hargL : 1/2≤(centerArgGrid b s).midpoint)
    (hargU : (centerArgGrid b s).midpoint≤3/2)
    (hz : 0<(centerZDenGrid b n s).lo)
    (hZ0 : 0<(centerZGrid b n s).lo) (hZ1 : (centerZGrid b n s).hi<1) :
    (NewCenterGridMid b n s).Encloses (initialNewtonProfile x) := by
  have he : initialNewtonProfile x = newCenter x := by
    change clampedCandidate newCoefficients x + extendedPerturbation
      (weightedBanachEquiv (0:WeightedBanach)) x = newCenter x
    rw [show clampedCandidate newCoefficients x = newCenter x from
      clampedCandidate_matches newCoefficients (⟨x,⟨hI.1.le,hI.2.le⟩⟩ : PhaseInterval)]
    simp [extendedPerturbation,weightedBanachEquiv]
  rw [he]
  have H := centerZGrid_sound b n hx hI.1.ne' hp harg0 hargL hargU hz
  exact encloses_mulGrid (centerAGrid_sound b hx hp)
    (encloses_subGrid (by simpa only [Rat.cast_one] using encloses_point 1)
      (encloses_mulGrid H (centerPolyMidpoint_sound b H hZ0 hZ1) b) b) b

def firstObservationProfileGrid : RatInterval := NewCenterGridMid 96 82 firstObservationGrid

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem firstObservationProfileGrid_sound :
    firstObservationProfileGrid.Encloses (initialNewtonProfile firstObservationPoint) := by
  apply NewCenterGridMid_sound _ _ firstObservationGrid_sound firstObservationPoint_range
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem firstObservationProfile_caps :
    (283645277/10^8:ℚ) ≤ firstObservationProfileGrid.lo ∧
      firstObservationProfileGrid.hi ≤ 283645278/10^8 := by decide +kernel

theorem firstObservationProfile_value :
    (283645277/10^8:ℝ) ≤ initialNewtonProfile firstObservationPoint ∧
      initialNewtonProfile firstObservationPoint ≤ 283645278/10^8 := by
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr firstObservationProfile_caps.1
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr firstObservationProfile_caps.2
  push_cast at h₁ h₂
  exact ⟨h₁.trans firstObservationProfileGrid_sound.1,firstObservationProfileGrid_sound.2.trans h₂⟩

#print axioms firstObservationProfile_value
end VortexM2
