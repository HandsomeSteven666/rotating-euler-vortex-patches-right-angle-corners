import VortexM2.RatActualProfile
import VortexM2.ExactGauss32

open Set
namespace VortexM2
open RatInterval

noncomputable def firstSourceNode (i : Fin 32) : ℝ :=
  (3/2:ℝ)+(1/32768:ℝ)*(2*gauss32Node i-1)

def firstSourceNodeGrid (i : Fin 32) : RatInterval :=
  let a : RatInterval := ⟨gauss32Bracket i 0,gauss32Bracket i 1⟩
  addGrid 96 (point (3/2))
    (mulGrid 96 (point (1/32768)) (subGrid 96 (mulGrid 96 (point 2) a) (point 1)))

theorem firstSourceNodeGrid_sound (i : Fin 32) : (firstSourceNodeGrid i).Encloses (firstSourceNode i) := by
  have hi := gauss32Node_bracket i
  have hi' : (⟨gauss32Bracket i 0,gauss32Bracket i 1⟩:RatInterval).Encloses (gauss32Node i) :=
    ⟨hi.1.le,hi.2.le⟩
  exact encloses_addGrid (by simpa only [Rat.cast_div,Rat.cast_ofNat] using encloses_point (3/2))
    (encloses_mulGrid
      (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using encloses_point (1/32768))
      (encloses_subGrid (encloses_mulGrid
        (by simpa only [Rat.cast_ofNat] using encloses_point 2) hi' 96)
        (by simpa only [Rat.cast_one] using encloses_point 1) 96) 96) 96

theorem firstSourceNode_range (i : Fin 32) : firstSourceNode i∈Ioo (0:ℝ) Real.pi := by
  have hh := gauss32Node_interior i
  unfold firstSourceNode
  exact ⟨by linarith [hh.1],by linarith [Real.pi_gt_d2,hh.2]⟩

def firstSourceProfileGrid (i : Fin 32) : RatInterval :=
  NewCenterGrid 96 82 (firstSourceNodeGrid i)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem firstSourceProfile_zero_sound :
    (firstSourceProfileGrid 0).Encloses (initialNewtonProfile (firstSourceNode 0)) := by
  apply NewCenterGrid_sound _ _ (firstSourceNodeGrid_sound 0) (firstSourceNode_range 0)
  all_goals decide +kernel

#print axioms firstSourceProfile_zero_sound

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem firstSourceProfile_zero_caps :
    (219122988/10^8:ℚ) ≤ (firstSourceProfileGrid 0).lo ∧
      (firstSourceProfileGrid 0).hi ≤ 219122989/10^8 := by decide +kernel

theorem firstSourceProfile_zero_value :
    (219122988/10^8:ℝ) ≤ initialNewtonProfile (firstSourceNode 0) ∧
      initialNewtonProfile (firstSourceNode 0) ≤ 219122989/10^8 := by
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr firstSourceProfile_zero_caps.1
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr firstSourceProfile_zero_caps.2
  push_cast at h₁ h₂
  exact ⟨h₁.trans firstSourceProfile_zero_sound.1,firstSourceProfile_zero_sound.2.trans h₂⟩

#print axioms firstSourceProfile_zero_value

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem firstSourceProfile_all_numeric (i : Fin 32) :
    (0 < (twoPiGrid 96).lo ∧ 0 < (centerArgGrid 96 (firstSourceNodeGrid i)).lo ∧
    1/2 ≤ (centerArgGrid 96 (firstSourceNodeGrid i)).midpoint ∧
    (centerArgGrid 96 (firstSourceNodeGrid i)).midpoint ≤ 3/2 ∧
    0 < (centerZDenGrid 96 82 (firstSourceNodeGrid i)).lo) ∧
    ((21912/10000:ℚ) ≤ (firstSourceProfileGrid i).lo ∧
      (firstSourceProfileGrid i).hi ≤ 21914/10000) := by
  fin_cases i <;> decide +kernel

theorem firstSourceProfile_all_values (i : Fin 32) :
    (21912/10000:ℝ) ≤ initialNewtonProfile (firstSourceNode i) ∧
      initialNewtonProfile (firstSourceNode i) ≤ 21914/10000 := by
  rcases firstSourceProfile_all_numeric i with ⟨⟨hp,ha,hL,hU,hz⟩,hl,hu⟩
  have H := NewCenterGrid_sound 96 82 (firstSourceNodeGrid_sound i) (firstSourceNode_range i) hp ha hL hU hz
  change (firstSourceProfileGrid i).Encloses (initialNewtonProfile (firstSourceNode i)) at H
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hu
  push_cast at h₁ h₂
  exact ⟨h₁.trans H.1,H.2.trans h₂⟩

#print axioms firstSourceProfile_all_values
end VortexM2
