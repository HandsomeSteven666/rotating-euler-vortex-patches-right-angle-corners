import VortexM2.ProbePotential

open Set MeasureTheory Filter
namespace VortexM2.Probe
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

abbrev roof : ℝ := 41/10
abbrev level : ℝ := 3/2
abbrev shift := height 7 roof - height 7 level
abbrev rate : ℝ := 2/((7:ℕ):ℝ)

theorem rate_pos : 0 < rate := by norm_num [rate]
theorem level_pos : 0 < level := by norm_num [level]
theorem gap : level < roof := by norm_num [level,roof]
theorem roof_pos : 0 < roof := level_pos.trans gap

theorem w4 : weight 7 4 ∈ Icc (31890/100000) (31900/100000) := by
  have he : Real.exp (8/7) ∈ Icc (3135714/1000000) (3135715/1000000) := by
    simpa using Arch.exp_bounds (arg := 8/7) (l := 3135714/1000000) (h := 3135715/1000000)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [weight,neg_mul,show (2/((7:ℕ):ℝ))*4 = 8/7 by norm_num [roof,level],
    Real.exp_neg,← one_div,mem_Icc,le_div_iff₀ (Real.exp_pos _),div_le_iff₀ (Real.exp_pos _)]
  constructor <;> linarith only [he.1,he.2]

theorem wR : weight 7 roof ∈ Icc (30992/100000) (30993/100000) := by
  have he : Real.exp (41/35) ∈ Icc (3226598/1000000) (3226599/1000000) := by
    simpa using Arch.exp_bounds (arg := 41/35) (l := 3226598/1000000) (h := 3226599/1000000)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [weight,neg_mul,show (2/((7:ℕ):ℝ))*roof = 41/35 by norm_num [roof,level],
    Real.exp_neg,← one_div,mem_Icc,le_div_iff₀ (Real.exp_pos _),div_le_iff₀ (Real.exp_pos _)]
  constructor <;> linarith only [he.1,he.2]

theorem wT : weight 7 level ∈ Icc (65143/100000) (65144/100000) := by
  have he : Real.exp (3/7) ∈ Icc (1535063/1000000) (1535064/1000000) := by
    simpa using Arch.exp_bounds (arg := 3/7) (l := 1535063/1000000) (h := 1535064/1000000)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [weight,neg_mul,show (2/((7:ℕ):ℝ))*level = 3/7 by norm_num [roof,level],
    Real.exp_neg,← one_div,mem_Icc,le_div_iff₀ (Real.exp_pos _),div_le_iff₀ (Real.exp_pos _)]
  constructor <;> linarith only [he.1,he.2]

theorem shifts : shift ∈ Icc (1195/1000) (6/5) := by
  unfold shift height
  push_cast
  constructor <;> linarith only [wR.1,wR.2,wT.1,wT.2]

theorem m4 : tollValue (1/4) < rectJb rate 4 := by
  have h := w4.1
  unfold rectJb rate tollValue
  unfold weight at h
  norm_num at h ⊢
  linarith only [h]

theorem mR : tollValue (1/16) < rectJb rate roof := by
  have h := wR.1
  unfold rectJb rate tollValue roof
  unfold weight roof at h
  norm_num at h ⊢
  linarith only [h]

end
end VortexM2.Probe
