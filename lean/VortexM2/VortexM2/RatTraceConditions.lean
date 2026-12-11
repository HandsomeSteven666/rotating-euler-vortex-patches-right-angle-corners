import VortexM2.RatActualTraceSound

open Set
namespace VortexM2
open RatInterval

def TaylorDomain (n : ℕ) (a : RatInterval) : Prop :=
  |a.lo|/(n.succ:ℚ)≤1/2 ∧ |a.hi|/(n.succ:ℚ)≤1/2 ∧ |a.midpoint|/(n.succ:ℚ)≤1/2

instance (n : ℕ) (a : RatInterval) : Decidable (TaylorDomain n a) := by unfold TaylorDomain; infer_instance

def SourceTraceConditions (i : Fin 32) : Prop :=
  TaylorDomain 64 (firstSourceProfileGrid i) ∧
  TaylorDomain 64 (firstSourceNodeGrid i) ∧
  TaylorDomain 64 (sourceHeightDiffGrid i) ∧
  TaylorDomain 64 (sourcePhaseDiffGrid i) ∧
  0 < (sourceDGrid i).lo ∧
  0 < (logRescale 96 (nodeLogRatioInputGrid i) 2).lo ∧
  (1/2:ℚ) ≤ (logRescale 96 (nodeLogRatioInputGrid i) 2).midpoint ∧
  (logRescale 96 (nodeLogRatioInputGrid i) 2).midpoint ≤ 3/2 ∧
  0 < (preciseArgGrid (preciseSourceNodeGrid i)).lo ∧
  (1/2:ℚ) ≤ (preciseArgGrid (preciseSourceNodeGrid i)).midpoint ∧
  (preciseArgGrid (preciseSourceNodeGrid i)).midpoint ≤ 3/2 ∧
  0 < (preciseZDenGrid (preciseSourceNodeGrid i)).lo

instance (i : Fin 32) : Decidable (SourceTraceConditions i) := by unfold SourceTraceConditions; infer_instance

theorem firstSourceProfile_sound (i : Fin 32) :
    (firstSourceProfileGrid i).Encloses (initialNewtonProfile (firstSourceNode i)) := by
  rcases firstSourceProfile_all_numeric i with ⟨⟨hp,ha,hL,hU,hz⟩,_⟩
  exact NewCenterGrid_sound 96 82 (firstSourceNodeGrid_sound i) (firstSourceNode_range i) hp ha hL hU hz

theorem sourceN_D_pos (i : Fin 32) : 0 < sourceN i ∧ 0 < sourceD i := by
  have hL : (11/10:ℝ)∈Icc (1:ℝ) (6/5) := by norm_num
  have hs : firstSourceNode i∈Icc (1:ℝ) 2 := by
    have q := gauss32Node_interior i
    unfold firstSourceNode
    exact ⟨by linarith [q.1],by linarith [q.2]⟩
  have H := firstTrace_regular_panel_log_lower (g:=initialNewtonProfile (firstSourceNode i))
    (t:=initialNewtonProfile firstObservationPoint) hL hs
  have he : Real.pi*Real.exp (1-11/10)=firstObservationPoint := by norm_num [firstObservationPoint]
  rw [he] at H
  exact ⟨(by norm_num : (0:ℝ)<1/5).trans_le H.1,(by norm_num : (0:ℝ)<1/20).trans_le H.2⟩

theorem sourceTraceGrid_sound (i : Fin 32) (h : SourceTraceConditions i) :
    (sourceTraceGrid i).Encloses (realRegTrace firstObservationPoint (initialNewtonProfile firstObservationPoint)
        (deriv initialNewtonProfile firstObservationPoint) (firstSourceNode i)) := by
  rcases h with ⟨hg,hs,hh,hp,hD,hk0,hkL,hkU,hz0,hzL,hzU,hzD⟩
  have hG := firstSourceProfile_sound i
  have hS := firstSourceNodeGrid_sound i
  have hΔh := encloses_subGrid firstObservationProfileGrid_sound hG 96
  have hΔs := encloses_subGrid hS firstObservationGrid_sound 96
  have hNGrid : (sourceNGrid i).Encloses (sourceN i) := encloses_subGrid
    (coshGrid_sound 96 64 hG hg.1 hg.2.1) (cosGrid_sound 96 64 hS hs.2.2) 96
  have hDGrid : (sourceDGrid i).Encloses (sourceD i) := encloses_subGrid
    (coshGrid_sound 96 64 hΔh hh.1 hh.2.1) (cosGrid_sound 96 64 hΔs hp.2.2) 96
  have hPos := sourceN_D_pos i
  have hLog : (nodeLogRatioGrid i).Encloses (Real.log (sourceN i)-Real.log (sourceD i)) := by
    rw [←Real.log_div hPos.1.ne' hPos.2.ne']
    exact logScaledGrid_sound 96 82 (encloses_divGrid hD hNGrid hDGrid 96)
      (div_pos hPos.1 hPos.2) 2 hk0 hkL hkU
  have hDecay : (sourceExpDecayGrid i).Encloses (Real.exp (-initialNewtonProfile (firstSourceNode i))) := by
    apply expGrid_sound 96 64 (encloses_neg hG)
    · simpa only [RatInterval.neg,abs_neg] using hg.2.1
    · simpa only [RatInterval.neg,abs_neg] using hg.1
  have hSlope := newCenterSlopeGrid_sound (preciseSourceNodeGrid_sound i) (firstSourceNode_range i)
    hz0 hzL hzU hzD
  rw [realRegTrace_eq_exp_log (firstSourceNode_range i) hPos.1.le hPos.2.le]
  exact encloses_mulGrid (encloses_mulGrid hDecay
    (encloses_subGrid hSlope observationSlopeGrid_sound 96) 96)
    (encloses_addGrid firstObservationProfileGrid_sound hLog 96) 96

#print axioms sourceTraceGrid_sound
end VortexM2
