import VortexM2.RatActualSlope
import VortexM2.FirstActualGaussEnclosure

open Set
namespace VortexM2
open RatInterval

theorem realRegTrace_eq_exp_log {s d t p : ℝ} (hs : s∈Ioo (0:ℝ) Real.pi)
    (hN : 0≤kernelN s (initialNewtonProfile s)) (hD : 0≤kernelDminus d t s (initialNewtonProfile s)) :
    realRegTrace d t p s = Real.exp (-initialNewtonProfile s)*
      (deriv initialNewtonProfile s-p)*
      (t+(Real.log (kernelN s (initialNewtonProfile s))-
        Real.log (kernelDminus d t s (initialNewtonProfile s)))) := by
  unfold realRegTrace complexRegTrace
  rw [complexNewCenter_real hs,complexNewCenter_deriv_real hs,complexRegN_real hs,
    complexRegD_real hs,←Complex.ofReal_log hN,←Complex.ofReal_log hD]
  rw [←Complex.ofReal_neg,←Complex.ofReal_exp,←Complex.ofReal_sub,←Complex.ofReal_add,←Complex.ofReal_sub,
    ←Complex.ofReal_mul,←Complex.ofReal_mul,Complex.ofReal_re]
  ring

def sourceExpDecayGrid (i : Fin 32) : RatInterval := expGrid 96 64 (firstSourceProfileGrid i).neg

def sourceTraceGrid (i : Fin 32) : RatInterval :=
  mulGrid 96 (mulGrid 96 (sourceExpDecayGrid i) (subGrid 96 (sourceSlopeGrid i) observationSlopeGrid))
    (addGrid 96 firstObservationProfileGrid (nodeLogRatioGrid i))

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem sourceExpDecayGrid_zero_sound :
    (sourceExpDecayGrid 0).Encloses (Real.exp (-initialNewtonProfile (firstSourceNode 0))) := by
  apply expGrid_sound _ _ (encloses_neg firstSourceProfile_zero_sound)
  · have h := firstSourceProfile_zero_caps
    change |-(firstSourceProfileGrid 0).hi|/(65:ℚ)≤1/2
    rw [abs_neg,abs_of_nonneg]
    · linarith [h.2]
    · have H := (firstSourceProfile_zero_sound.1.trans firstSourceProfile_zero_sound.2)
      have H' : (firstSourceProfileGrid 0).lo≤(firstSourceProfileGrid 0).hi := by exact_mod_cast H
      linarith [h.1,H']
  · have h := firstSourceProfile_zero_caps
    change |-(firstSourceProfileGrid 0).lo|/(65:ℚ)≤1/2
    rw [abs_neg,abs_of_nonneg]
    · have H := (firstSourceProfile_zero_sound.1.trans firstSourceProfile_zero_sound.2)
      have H' : (firstSourceProfileGrid 0).lo≤(firstSourceProfileGrid 0).hi := by exact_mod_cast H
      linarith [h.2,H']
    · linarith [h.1]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem sourceTraceGrid_zero_sound :
    (sourceTraceGrid 0).Encloses
      (realRegTrace firstObservationPoint (initialNewtonProfile firstObservationPoint)
        (deriv initialNewtonProfile firstObservationPoint) (firstSourceNode 0)) := by
  have hL : (11/10:ℝ)∈Icc (1:ℝ) (6/5) := by norm_num
  have hs : firstSourceNode 0∈Icc (1:ℝ) 2 := by
    have q := gauss32Node_interior 0
    unfold firstSourceNode
    exact ⟨by linarith [q.1],by linarith [q.2]⟩
  have H := firstTrace_regular_panel_log_lower (g:=initialNewtonProfile (firstSourceNode 0))
    (t:=initialNewtonProfile firstObservationPoint) hL hs
  have he : Real.pi*Real.exp (1-11/10)=firstObservationPoint := by norm_num [firstObservationPoint]
  rw [he] at H
  have hN' : 0 ≤ sourceN 0 := (by norm_num : (0:ℝ)≤1/5).trans H.1
  have hD' : 0 ≤ sourceD 0 := (by norm_num : (0:ℝ)≤1/20).trans H.2
  rw [realRegTrace_eq_exp_log (firstSourceNode_range 0) hN' hD']
  exact encloses_mulGrid (encloses_mulGrid sourceExpDecayGrid_zero_sound
    (encloses_subGrid sourceSlopeGrid_zero_sound observationSlopeGrid_sound 96) 96)
    (encloses_addGrid firstObservationProfileGrid_sound nodeLogRatioGrid_zero_sound 96) 96


#print axioms sourceTraceGrid_zero_sound
end VortexM2
