import VortexM2.DozenData
import VortexM2.SoloDensity

open Set MeasureTheory
namespace VortexM2.Dozen
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ}

theorem B_eq (hs : s ∈ Icc 0 Real.pi) :
    s * B s = 4 * Real.pi * Low.den s * continuousNormalizedMultiplier old s := by
  by_cases h : s = 0
  · simp [Low.den,h]
  have hh : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm h)
  have hl : 0 < endpointWeight s := zero_lt_one.trans_le (endpointWeight_ge_one ⟨s,hs⟩ hh)
  rw [continuousNormalizedMultiplier,if_neg h,boundary_two]
  change s*B s = 4*Real.pi*Low.den s*(1/(4*Real.pi)*B s/(s*endpointWeight s))
  unfold Low.den
  field_simp
  ring

theorem dne (e : oldMultiplierAbs) (hd : d ∈ Ioc 0 Real.pi) : d * B d ≠ 0 := by
  have ha : 0 < continuousNormalizedMultiplier old d :=
    lt_of_lt_of_le (by norm_num : (0:ℝ)<57/2500)
      (m2_multiplier_interval e ⟨d,hd.1.le,hd.2⟩).1
  rw [B_eq (show d ∈ Icc 0 Real.pi from ⟨hd.1.le,hd.2⟩)]
  exact mul_ne_zero (mul_ne_zero (by positivity) (Low.den_pos hd).ne') ha.ne'

theorem v_cont (i : Id) : ContinuousOn (v i) (Icc 0 Real.pi) := by
  refine ((ratio_cont i).mul ((continuousOn_const (c := 4*Real.pi) |>.mul
    Solo.den_cont.continuousOn).mul oldCenter_multiplier_continuous)).congr ?_
  intro t ht
  exact congrArg (ratio i t * ·) (B_eq ht)

theorem v_int (i : Id) : Integrable (v i) phaseMeasure :=
  (v_cont i).integrableOn_Icc.mono_set Ioc_subset_Icc_self

end
end VortexM2.Dozen
