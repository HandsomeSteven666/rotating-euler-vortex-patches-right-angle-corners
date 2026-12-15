import VortexM2.DozenRows

open Set MeasureTheory
namespace VortexM2.Dozen
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ}

def Trace : Prop := ∀ d ∈ Ioc 0 Real.pi, |Low.traceF 2 initialNewtonProfile d| ≤ residualCap

theorem at_phase (hd : d ∈ Ioc 0 Real.pi) :
    Low.traceF 2 initialNewtonProfile d = initialNewtonTrace d / Low.den d := by
  have g : GoodPhaseProfile initialNewtonProfile (5*Real.pi) :=
    newCenter_goodProfile 0 (by simp [radius])
  have h : Sector.Cap initialNewtonProfile (5*Real.pi) 5 :=
    fun s hs => ⟨g.nonneg s hs,g.cap s hs,g.cone s hs⟩
  have hd' : d ∈ Icc 0 Real.pi := ⟨hd.1.le,hd.2⟩
  rw [Low.traceF,initialNewtonTrace_eq hd',Sector.H_eq (by decide) hd'
    (g.nonneg d hd) g.continuous.measurable h,unnormalizedResidual,
    intervalIntegral.integral_of_le Real.pi_pos.le]
  simp only [Sector.inner,weight_two,kernel_two,Sector.μ]

theorem eval_norm (x : PhaseInterval) (hx : 0 < (x:ℝ)) :
    (newCenter_residualExtension 0).1 x = Low.traceF 2 initialNewtonProfile x := by
  have h0 : ‖(0:WeightedBanach)‖ ≤ radius := by simp [radius]
  rw [at_phase ⟨hx,x.2.2⟩,initialNewtonTrace_eq x.2,
    newCenter_residualExtension,dif_pos h0,newCenter_residualGraph_apply _ _ _ hx]
  rfl

theorem trace_iff : Trace ↔ ‖newCenter_residualExtension 0‖ ≤ residualCap := by
  have hn : 0 ≤ residualCap := by norm_num [residualCap]
  constructor
  · intro h
    apply (ContinuousMap.norm_le (newCenter_residualExtension 0).1 hn).mpr
    intro x
    rcases x.2.1.eq_or_lt with hz|hp
    · have hx : x = zeroPhase := Subtype.ext hz.symm
      rw [hx,show (newCenter_residualExtension 0).1 zeroPhase = 0 from
        (newCenter_residualExtension 0).2,norm_zero]
      exact hn
    rw [Real.norm_eq_abs,eval_norm x hp]
    exact h x ⟨hp,x.2.2⟩
  intro h d hd
  let x : PhaseInterval := ⟨d,hd.1.le,hd.2⟩
  change |Low.traceF 2 initialNewtonProfile x| ≤ residualCap
  rw [← eval_norm x hd.1,← Real.norm_eq_abs]
  exact (ContinuousMap.norm_coe_le_norm (newCenter_residualExtension 0).1 x).trans h

theorem of_nodes (h : Nodes.Inputs) : Trace :=
  trace_iff.mpr (m2_residual_norm h.regular_trace h.endpoint)

#print axioms trace_iff

end
end VortexM2.Dozen
