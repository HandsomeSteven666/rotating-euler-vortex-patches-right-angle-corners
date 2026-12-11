import VortexM2.RatChebEval
import VortexM2.RatElementaryEval
import VortexM2.ComplexProfileExtension

namespace VortexM2
open RatInterval Set

def twoPiGrid (bits : ℕ) : RatInterval := mulGrid bits (point 2) RatInterval.pi

theorem twoPiGrid_sound (bits : ℕ) : (twoPiGrid bits).Encloses (2*Real.pi) :=
  encloses_mulGrid (by simpa only [Rat.cast_ofNat] using encloses_point 2) encloses_pi bits

def centerAGrid (b : ℕ) (s : RatInterval) : RatInterval :=
  mulGrid b s (subGrid b (point 1) (divGrid b s (twoPiGrid b)))

theorem centerAGrid_sound (b : ℕ) {s : RatInterval} {x : ℝ} (hx : s.Encloses x)
    (hp : 0<(twoPiGrid b).lo) : (centerAGrid b s).Encloses (centerA x) := by
  exact encloses_mulGrid hx
    (encloses_subGrid (by simpa only [Rat.cast_one] using encloses_point 1)
      (encloses_divGrid hp hx (twoPiGrid_sound b) b) b) b

def centerArgGrid (b : ℕ) (s : RatInterval) : RatInterval :=
  divGrid b (mulGrid b (point 2) (centerAGrid b s)) RatInterval.pi

theorem centerArgGrid_sound (b : ℕ) {s : RatInterval} {x : ℝ} (hx : s.Encloses x)
    (hp : 0<(twoPiGrid b).lo) : (centerArgGrid b s).Encloses (centerArg x) := by
  exact encloses_divGrid (by norm_num [RatInterval.pi])
    (encloses_mulGrid (by simpa only [Rat.cast_ofNat] using encloses_point 2) (centerAGrid_sound b hx hp) b)
    encloses_pi b

def centerZDenGrid (b n : ℕ) (s : RatInterval) : RatInterval :=
  subGrid b (point 1) (logGrid b n (centerArgGrid b s))

def centerZGrid (b n : ℕ) (s : RatInterval) : RatInterval :=
  divGrid b (point 1) (centerZDenGrid b n s)

def NewCenterGrid (b n : ℕ) (s : RatInterval) : RatInterval :=
  let z := centerZGrid b n s
  mulGrid b (centerAGrid b s) (subGrid b (point 1)
    (mulGrid b z (centerPolyFast b newCoefficients z)))

theorem centerZGrid_sound (b n : ℕ) {s : RatInterval} {x : ℝ} (hx : s.Encloses x)
    (hx0 : x≠0) (hp : 0<(twoPiGrid b).lo)
    (harg0 : 0<(centerArgGrid b s).lo) (hargL : 1/2≤(centerArgGrid b s).midpoint)
    (hargU : (centerArgGrid b s).midpoint≤3/2)
    (hz : 0<(centerZDenGrid b n s).lo) :
    (centerZGrid b n s).Encloses (centerZ x) := by
  unfold centerZ
  rw [if_neg hx0,←one_div]
  exact encloses_divGrid hz (by simpa only [Rat.cast_one] using encloses_point 1)
    (encloses_subGrid (by simpa only [Rat.cast_one] using encloses_point 1)
      (logGrid_sound b n (centerArgGrid_sound b hx hp) harg0 hargL hargU) b) b

theorem NewCenterGrid_sound (b n : ℕ) {s : RatInterval} {x : ℝ} (hx : s.Encloses x)
    (hI : x∈Ioo (0:ℝ) Real.pi) (hp : 0<(twoPiGrid b).lo)
    (harg0 : 0<(centerArgGrid b s).lo) (hargL : 1/2≤(centerArgGrid b s).midpoint)
    (hargU : (centerArgGrid b s).midpoint≤3/2)
    (hz : 0<(centerZDenGrid b n s).lo) :
    (NewCenterGrid b n s).Encloses (initialNewtonProfile x) := by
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
      (encloses_mulGrid H (centerPolyFast_sound b newCoefficients H) b) b) b

#print axioms NewCenterGrid_sound

def sourceCenterPoint : RatInterval := point (3/2)
def sourceCenterProfile : RatInterval := NewCenterGrid 96 82 sourceCenterPoint

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem sourceCenterProfile_caps :
    (219125679/10^8:ℚ)≤sourceCenterProfile.lo ∧ sourceCenterProfile.hi≤219125680/10^8 := by
  decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem sourceCenterProfile_sound : sourceCenterProfile.Encloses (initialNewtonProfile (3/2)) := by
  apply NewCenterGrid_sound
  · simpa [sourceCenterPoint,Rat.cast_div] using encloses_point (3/2)
  · exact ⟨by norm_num,by linarith [Real.pi_gt_d2]⟩
  all_goals decide +kernel

theorem sourceCenterProfile_value :
    (219125679/10^8:ℝ) ≤ initialNewtonProfile (3/2) ∧
      initialNewtonProfile (3/2) ≤ 219125680/10^8 := by
  have h₁ : (219125679/10^8:ℝ)≤(sourceCenterProfile.lo:ℝ) := by
    have h := (Rat.cast_le (K:=ℝ)).mpr sourceCenterProfile_caps.1
    push_cast at h
    exact h
  have h₂ : (sourceCenterProfile.hi:ℝ)≤(219125680/10^8:ℝ) := by
    have h := (Rat.cast_le (K:=ℝ)).mpr sourceCenterProfile_caps.2
    push_cast at h
    exact h
  exact ⟨h₁.trans sourceCenterProfile_sound.1,sourceCenterProfile_sound.2.trans h₂⟩

#print axioms sourceCenterProfile_value
end VortexM2
