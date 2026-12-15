import VortexM2.RankRows
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

open Set MeasureTheory
namespace VortexM2.Solo
open Rank Scalar Low
noncomputable section
variable {d s : ℝ}

abbrev F := graph c3 0
abbrev B := total 3 F
abbrev R := physical 3 F

def ratio (s : ℝ) := (s^2 + 4*s - 13/2) / (11 * (s+1/4)^2)
def v (s : ℝ) := ratio s * (s * B s)

theorem den_cont : Continuous den := by
  have he : den = fun t => t * (t * (1 + Real.log Real.pi) - t * Real.log t) := by
    funext t
    by_cases h : t = 0
    · simp [den,h]
    rw [den,endpointWeight,Real.log_div Real.pi_pos.ne' h]
    ring
  rw [he]
  exact continuous_id.mul ((continuous_id.mul continuous_const).sub Real.continuous_mul_log)

theorem B_eq (hs : s ∈ Icc 0 Real.pi) :
    s * B s = 4 * Real.pi * den s * diag 3 F s := by
  by_cases h : s = 0
  · simp [den,h]
  have hh : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm h)
  have hl : 0 < endpointWeight s := zero_lt_one.trans_le (endpointWeight_ge_one ⟨s,hs⟩ hh)
  rw [diag,if_neg h]
  change s * B s = 4 * Real.pi * den s * (1/(4*Real.pi) * B s / (s * endpointWeight s))
  unfold den
  field_simp
  ring

theorem v_cont : ContinuousOn v (Icc 0 Real.pi) := by
  have hc : ContinuousOn ratio (Icc 0 Real.pi) := by
    unfold ratio
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro t ht
    have := ht.1
    positivity
  refine (hc.mul ((continuousOn_const (c := 4*Real.pi) |>.mul den_cont.continuousOn).mul
    (diag_cont (m := 3) (by decide) (profile c3_sum Low.mem) (tight c3_sum Low.mem)))).congr ?_
  intro t ht
  exact congrArg (ratio t * ·) (B_eq ht)

theorem v_int : Integrable v phaseMeasure := (v_cont.integrableOn_Icc).mono_set Ioc_subset_Icc_self

end
end VortexM2.Solo
