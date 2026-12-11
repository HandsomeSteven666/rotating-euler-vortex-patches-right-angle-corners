import VortexM2.RatChebDerivative
import VortexM2.RatPiPrecise
import VortexM2.RatActualNodeLogs

open Set
namespace VortexM2
open RatInterval

def preciseTwoPi : RatInterval := mulGrid 224 (point 2) piPrecise

theorem preciseTwoPi_sound : preciseTwoPi.Encloses (2*Real.pi) :=
  encloses_mulGrid (by simpa only [Rat.cast_ofNat] using encloses_point 2) encloses_piPrecise 224

def preciseAGrid (s : RatInterval) : RatInterval :=
  mulGrid 224 s (subGrid 224 (point 1) (divGrid 224 s preciseTwoPi))

def preciseArgGrid (s : RatInterval) : RatInterval :=
  divGrid 224 (mulGrid 224 (point 2) (preciseAGrid s)) piPrecise

def preciseZDenGrid (s : RatInterval) : RatInterval :=
  subGrid 224 (point 1) (logGrid 224 206 (preciseArgGrid s))

def preciseZGrid (s : RatInterval) : RatInterval :=
  divGrid 224 (point 1) (preciseZDenGrid s)

theorem preciseAGrid_sound {s : RatInterval} {x : ℝ} (hx : s.Encloses x) :
    (preciseAGrid s).Encloses (centerA x) := by
  exact encloses_mulGrid hx
    (encloses_subGrid (by simpa only [Rat.cast_one] using encloses_point 1)
      (encloses_divGrid (by decide +kernel) hx preciseTwoPi_sound 224) 224) 224

theorem preciseArgGrid_sound {s : RatInterval} {x : ℝ} (hx : s.Encloses x) :
    (preciseArgGrid s).Encloses (centerArg x) := by
  exact encloses_divGrid (by decide +kernel)
    (encloses_mulGrid (by simpa only [Rat.cast_ofNat] using encloses_point 2)
       (preciseAGrid_sound hx) 224) encloses_piPrecise 224

theorem preciseZGrid_sound {s : RatInterval} {x : ℝ} (hx : s.Encloses x) (hx0 : x≠0)
    (ha : 0<(preciseArgGrid s).lo) (hL : (1/2:ℚ)≤(preciseArgGrid s).midpoint)
    (hU : (preciseArgGrid s).midpoint≤3/2) (hz : 0<(preciseZDenGrid s).lo) :
    (preciseZGrid s).Encloses (centerZ x) := by
  unfold centerZ
  rw [if_neg hx0,←one_div]
  exact encloses_divGrid hz (by simpa only [Rat.cast_one] using encloses_point 1)
    (encloses_subGrid (by simpa only [Rat.cast_one] using encloses_point 1)
      (logGrid_sound 224 206 (preciseArgGrid_sound hx) ha hL hU) 224) 224

def newCenterSlopeGrid (s : RatInterval) : RatInterval :=
  let z := preciseZGrid s
  let p := centerPolyFast 224 newCoefficients z
  let pd := centerPolyDerivGrid 224 newCoefficients z
  let v := subGrid 224 (point 1) (divGrid 224 s piPrecise)
  mulGrid 224 v (subGrid 224 (subGrid 224 (point 1) (mulGrid 224 z p))
    (mulGrid 224 (mulGrid 224 z z) (addGrid 224 p (mulGrid 224 z pd))))

theorem newCenterSlopeGrid_sound {s : RatInterval} {x : ℝ} (hx : s.Encloses x)
    (hi : x∈Ioo (0:ℝ) Real.pi) (ha : 0<(preciseArgGrid s).lo)
    (hL : (1/2:ℚ)≤(preciseArgGrid s).midpoint)
    (hU : (preciseArgGrid s).midpoint≤3/2) (hz : 0<(preciseZDenGrid s).lo) :
    (newCenterSlopeGrid s).Encloses (deriv initialNewtonProfile x) := by
  have H := preciseZGrid_sound hx hi.1.ne' ha hL hU hz
  have hP := centerPolyFast_sound 224 newCoefficients H
  have hPd := centerPolyDerivGrid_sound 224 newCoefficients H
  have h1 : (point 1).Encloses (1:ℝ) := by simpa only [Rat.cast_one] using encloses_point 1
  have hpi : 0<piPrecise.lo := by decide +kernel
  rw [initial_profile_deriv_eq_mono hi,monoExpr_eq,pow_two]
  exact encloses_mulGrid (encloses_subGrid h1 (encloses_divGrid hpi hx encloses_piPrecise 224) 224)
    (encloses_subGrid (encloses_subGrid h1 (encloses_mulGrid H hP 224) 224)
      (encloses_mulGrid (encloses_mulGrid H H 224)
        (encloses_addGrid hP (encloses_mulGrid H hPd 224) 224) 224) 224) 224

def preciseSourceNodeGrid (i : Fin 32) : RatInterval :=
  let a : RatInterval := ⟨gauss32Bracket i 0,gauss32Bracket i 1⟩
  addGrid 224 (point (3/2))
    (mulGrid 224 (point (1/32768)) (subGrid 224 (mulGrid 224 (point 2) a) (point 1)))

theorem preciseSourceNodeGrid_sound (i : Fin 32) : (preciseSourceNodeGrid i).Encloses (firstSourceNode i) := by
  have hi := gauss32Node_bracket i
  have hi' : (⟨gauss32Bracket i 0,gauss32Bracket i 1⟩:RatInterval).Encloses (gauss32Node i) :=
    ⟨hi.1.le,hi.2.le⟩
  exact encloses_addGrid (by simpa only [Rat.cast_div,Rat.cast_ofNat] using encloses_point (3/2))
    (encloses_mulGrid
      (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using encloses_point (1/32768))
      (encloses_subGrid (encloses_mulGrid
        (by simpa only [Rat.cast_ofNat] using encloses_point 2) hi' 224)
        (by simpa only [Rat.cast_one] using encloses_point 1) 224) 224) 224

def preciseObservationGrid : RatInterval :=
  mulGrid 224 piPrecise (expGrid 224 84 (point (-1/10)))

theorem preciseObservationGrid_sound : preciseObservationGrid.Encloses firstObservationPoint := by
  apply encloses_mulGrid encloses_piPrecise
  apply expGrid_sound 224 84
  · simpa only [Rat.cast_div,Rat.cast_neg,Rat.cast_one,Rat.cast_ofNat] using encloses_point (-1/10)
  · decide +kernel
  · decide +kernel

def observationSlopeGrid : RatInterval := newCenterSlopeGrid preciseObservationGrid
def sourceSlopeGrid (i : Fin 32) : RatInterval := newCenterSlopeGrid (preciseSourceNodeGrid i)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem observationSlopeGrid_sound :
    observationSlopeGrid.Encloses (deriv initialNewtonProfile firstObservationPoint) := by
  apply newCenterSlopeGrid_sound preciseObservationGrid_sound firstObservationPoint_range
  all_goals decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem sourceSlopeGrid_zero_sound :
    (sourceSlopeGrid 0).Encloses (deriv initialNewtonProfile (firstSourceNode 0)) := by
  apply newCenterSlopeGrid_sound (preciseSourceNodeGrid_sound 0) (firstSourceNode_range 0)
  all_goals decide +kernel

#print axioms observationSlopeGrid_sound
#print axioms sourceSlopeGrid_zero_sound
end VortexM2
