import VortexM2.SixPotential

open Set MeasureTheory Filter
namespace VortexM2.Six
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

abbrev roof : ℝ := 17/5
abbrev level := Probe.level
abbrev seam : ℝ := 11/4
abbrev shift := height 6 roof - height 6 level
abbrev rate : ℝ := 2/((6:ℕ):ℝ)

theorem level_pos : 0 < level := Probe.level_pos
theorem gap : level < roof := by norm_num [level,Probe.level,roof]
theorem roof_pos : 0 < roof := level_pos.trans gap
theorem zones : level < seam ∧ seam < roof := by norm_num [level,Probe.level,seam,roof]
theorem rate_pos : 0 < rate := by norm_num [rate]

theorem wA : weight 6 (16/5) ∈ Icc (34415/100000) (34416/100000) := by
  have he : Real.exp (16/15) ∈ Icc (29056777/10000000) (29056778/10000000) := by
    simpa using Arch.exp_bounds (arg := 16/15) (l := 29056777/10000000) (h := 29056778/10000000)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [weight,neg_mul,show (2/((6:ℕ):ℝ))*(16/5) = 16/15 by norm_num [roof,level,Probe.level,seam],
    Real.exp_neg,← one_div,mem_Icc,le_div_iff₀ (Real.exp_pos _),div_le_iff₀ (Real.exp_pos _)]
  constructor <;> linarith only [he.1,he.2]

theorem wR : weight 6 roof ∈ Icc (32195/100000) (32196/100000) := by
  have he : Real.exp (17/15) ∈ Icc (31059925/10000000) (31059926/10000000) := by
    simpa using Arch.exp_bounds (arg := 17/15) (l := 31059925/10000000) (h := 31059926/10000000)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [weight,neg_mul,show (2/((6:ℕ):ℝ))*roof = 17/15 by norm_num [roof,level,Probe.level,seam],
    Real.exp_neg,← one_div,mem_Icc,le_div_iff₀ (Real.exp_pos _),div_le_iff₀ (Real.exp_pos _)]
  constructor <;> linarith only [he.1,he.2]

theorem wT : weight 6 level ∈ Icc (60653/100000) (60654/100000) := by
  have he : Real.exp (1/2) ∈ Icc (16487212/10000000) (16487213/10000000) := by
    simpa using Arch.exp_bounds (arg := 1/2) (l := 16487212/10000000) (h := 16487213/10000000)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [weight,neg_mul,show (2/((6:ℕ):ℝ))*level = 1/2 by norm_num [roof,level,Probe.level,seam],
    Real.exp_neg,← one_div,mem_Icc,le_div_iff₀ (Real.exp_pos _),div_le_iff₀ (Real.exp_pos _)]
  constructor <;> linarith only [he.1,he.2]

theorem wP : weight 6 seam ∈ Icc (39984/100000) (39985/100000) := by
  have he : Real.exp (11/12) ∈ Icc (25009400/10000000) (25009401/10000000) := by
    simpa using Arch.exp_bounds (arg := 11/12) (l := 25009400/10000000) (h := 25009401/10000000)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [weight,neg_mul,show (2/((6:ℕ):ℝ))*seam = 11/12 by norm_num [roof,level,Probe.level,seam],
    Real.exp_neg,← one_div,mem_Icc,le_div_iff₀ (Real.exp_pos _),div_le_iff₀ (Real.exp_pos _)]
  constructor <;> linarith only [he.1,he.2]

theorem shifts : shift ∈ Icc (8536/10000) (854/1000) := by
  unfold shift height
  push_cast
  constructor <;> linarith only [wR.1,wR.2,wT.1,wT.2]

theorem mA : tollValue (2/5) < rectJb rate (16/5) := by
  have h := wA.1
  unfold rectJb rate tollValue
  unfold weight at h
  norm_num at h ⊢
  linarith only [h]

theorem mR : tollValue (1/9) < rectJb rate roof := by
  have h := wR.1
  unfold rectJb rate tollValue roof
  unfold weight roof at h
  norm_num at h ⊢
  linarith only [h]

theorem feeA (ht : 2 ≤ t) : CostOK t (2/5) := by
  refine ⟨by linarith,by norm_num,?_⟩
  apply (Real.exp_le_exp.mpr (show 1-t ≤ -1 by linarith)).trans
  rw [Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  linarith only [Real.exp_one_gt_d9]

theorem feeR (ht : 16/5 ≤ t) : CostOK t (1/9) := by
  refine ⟨by linarith,by norm_num,?_⟩
  apply (Real.exp_le_exp.mpr (show 1-t ≤ -(11/5) by linarith)).trans
  rw [Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  have he := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 11/5 by norm_num) 10
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  linarith

end
end VortexM2.Six
