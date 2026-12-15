import VortexM2.FivePotential

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

theorem feeA (ht : 5/3 ≤ t) : Six.CostOK t (13/25) := by
  refine ⟨ht,by norm_num,?_⟩
  apply (Real.exp_le_exp.mpr (show 1-t ≤ -(2/3) by linarith)).trans
  rw [Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 2/3 by norm_num) 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

theorem feeB (ht : 23/10 ≤ t) : Six.CostOK t (7/25) := by
  refine ⟨by linarith,by norm_num,?_⟩
  apply (Real.exp_le_exp.mpr (show 1-t ≤ -(13/10) by linarith)).trans
  rw [Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 13/10 by norm_num) 6
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

theorem mA : Six.tollValue (13/25) < rectJb rate (23/10) := by
  have he : Real.exp (23/25) ∈ Icc (25092/10000) (25093/10000) := by
    simpa using Arch.exp_bounds (arg := 23/25) (l := 25092/10000) (h := 25093/10000)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hw : 10000/25093 ≤ Real.exp (-rate*(23/10)) := by
    rw [neg_mul,show rate*(23/10) = 23/25 by norm_num [rate,gate,roof],
      Real.exp_neg,← one_div,div_le_div_iff₀ (by norm_num) (Real.exp_pos _)]
    linarith only [he.2]
  norm_num [rectJb,rate,gate,roof,Six.tollValue,tollValue] at hw ⊢
  linarith only [hw]

theorem mB : Six.tollValue (7/25) < rectJb rate gate := by
  have he : Real.exp (51/50) ∈ Icc (27731/10000) (27732/10000) := by
    simpa using Arch.exp_bounds (arg := 51/50) (l := 27731/10000) (h := 27732/10000)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hw : 10000/27732 ≤ Real.exp (-rate*gate) := by
    rw [neg_mul,show rate*gate = 51/50 by norm_num [rate,gate,roof],
      Real.exp_neg,← one_div,div_le_div_iff₀ (by norm_num) (Real.exp_pos _)]
    linarith only [he.2]
  norm_num [rectJb,rate,gate,roof,Six.tollValue,tollValue] at hw ⊢
  linarith only [hw]

theorem mR : tollValue < rectJb rate roof := by
  have he : Real.exp (57/50) ∈ Icc (31267/10000) (31268/10000) := by
    simpa using Arch.exp_bounds (arg := 57/50) (l := 31267/10000) (h := 31268/10000)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hw : 10000/31268 ≤ Real.exp (-rate*roof) := by
    rw [neg_mul,show rate*roof = 57/50 by norm_num [rate,gate,roof],
      Real.exp_neg,← one_div,div_le_div_iff₀ (by norm_num) (Real.exp_pos _)]
    linarith only [he.2]
  norm_num [rectJb,rate,gate,roof,Six.tollValue,tollValue] at hw ⊢
  linarith only [hw]

end
end VortexM2.Five
