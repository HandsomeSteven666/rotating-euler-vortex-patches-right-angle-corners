import VortexM2.WideReflectedPanel

open Set
namespace VortexM2
open RatInterval

def reflectedPhaseGrid (i : Fin 32) : RatInterval :=
  addGrid 96 (firstSourceNodeGrid i) firstObservationGrid

def reflectedDGrid (i : Fin 32) : RatInterval :=
  subGrid 96 (coshGrid 96 64 (sourceHeightDiffGrid i)) (cosGrid 96 64 (reflectedPhaseGrid i))

noncomputable def reflectedD (i : Fin 32) : ℝ :=
  kernelDplus firstObservationPoint (initialNewtonProfile firstObservationPoint)
    (firstSourceNode i) (initialNewtonProfile (firstSourceNode i))

def reflectedRatioInput (i : Fin 32) : RatInterval := divGrid 96 (sourceNGrid i) (reflectedDGrid i)

def reflectedLogRatio (i : Fin 32) : RatInterval := logScaledGrid 96 82 (reflectedRatioInput i) 2

def reflectedConditions (i : Fin 32) : Prop :=
  TaylorDomain 64 (reflectedPhaseGrid i) ∧ 0 < (reflectedDGrid i).lo ∧
  0 < (logRescale 96 (reflectedRatioInput i) 2).lo ∧
  (1/2:ℚ) ≤ (logRescale 96 (reflectedRatioInput i) 2).midpoint ∧
  (logRescale 96 (reflectedRatioInput i) 2).midpoint ≤ 3/2

instance (i : Fin 32) : Decidable (reflectedConditions i) := by unfold reflectedConditions; infer_instance

def reflectedNumericTrace (i : Fin 32) : RatInterval :=
  mulGrid 96 (mulGrid 96 (sourceExpDecayGrid i)
    (subGrid 96 (newCenterSlopeGrid (preciseSourceNodeGrid i)).neg observationSlopeGrid))
    (addGrid 96 firstObservationProfileGrid (reflectedLogRatio i))

theorem reflectedNumericTrace_sound (i : Fin 32) (h : SourceTraceConditions i)
    (hR : reflectedConditions i) :
    (reflectedNumericTrace i).Encloses
      (-realRegTrace (2*Real.pi-firstObservationPoint) (initialNewtonProfile firstObservationPoint)
        (-deriv initialNewtonProfile firstObservationPoint) (firstSourceNode i)) := by
  rcases h with ⟨hg,hs,hh,_,_,_,_,_,hz0,hzL,hzU,hzD⟩
  rcases hR with ⟨hap,hD,hk0,hkL,hkU⟩
  have hG := firstSourceProfile_sound i
  have hS := firstSourceNodeGrid_sound i
  have hΔh := encloses_subGrid firstObservationProfileGrid_sound hG 96
  have hΔs := encloses_addGrid hS firstObservationGrid_sound 96
  have hNGrid : (sourceNGrid i).Encloses (sourceN i) := encloses_subGrid
    (coshGrid_sound 96 64 hG hg.1 hg.2.1) (cosGrid_sound 96 64 hS hs.2.2) 96
  have hDGrid : (reflectedDGrid i).Encloses (reflectedD i) := encloses_subGrid
    (coshGrid_sound 96 64 hΔh hh.1 hh.2.1) (cosGrid_sound 96 64 hΔs hap.2.2) 96
  have hDpos : 0 < reflectedD i :=
    (show 0<((reflectedDGrid i).lo:ℝ) by exact_mod_cast hD).trans_le hDGrid.1
  have hNpos := (sourceN_D_pos i).1
  have hLog : (reflectedLogRatio i).Encloses (Real.log (sourceN i)-Real.log (reflectedD i)) := by
    rw [←Real.log_div hNpos.ne' hDpos.ne']
    exact logScaledGrid_sound 96 82 (encloses_divGrid hD hNGrid hDGrid 96)
      (div_pos hNpos hDpos) 2 hk0 hkL hkU
  have hDecay : (sourceExpDecayGrid i).Encloses (Real.exp (-initialNewtonProfile (firstSourceNode i))) := by
    apply expGrid_sound 96 64 (encloses_neg hG)
    · simpa only [RatInterval.neg,abs_neg] using hg.2.1
    · simpa only [RatInterval.neg,abs_neg] using hg.1
  have hSlope := newCenterSlopeGrid_sound (preciseSourceNodeGrid_sound i) (firstSourceNode_range i)
    hz0 hzL hzU hzD
  have hs' : firstSourceNode i∈Icc (1:ℝ) 2 := by
    have q := gauss32Node_interior i
    unfold firstSourceNode
    exact ⟨by linarith [q.1],by linarith [q.2]⟩
  rw [reflected_reg_trace_eq_exp_log hs']
  exact encloses_mulGrid (encloses_mulGrid hDecay
    (encloses_subGrid (encloses_neg hSlope) observationSlopeGrid_sound 96) 96)
    (encloses_addGrid firstObservationProfileGrid_sound hLog 96) 96

#print axioms reflectedNumericTrace_sound
end VortexM2

