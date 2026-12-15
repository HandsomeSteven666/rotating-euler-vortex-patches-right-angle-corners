import VortexM2.FiveReduction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

abbrev level : ℝ := 11/10
abbrev shift := height 5 roof - height 5 level

theorem inside : level ∈ Ioo 0 roof := by norm_num [level,roof]

theorem expT : Real.exp level ∈ Icc (3004/1000) (3005/1000) := by
  have he := Arch.exp_bounds (arg := (11/10)) (l := 3004/1000) (h := 3005/1000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [rate,level,roof] at he ⊢
  exact he

theorem expM : Real.exp roof ∈ Icc (17) (18) := by
  have he := Arch.exp_bounds (arg := (57/20)) (l := 17) (h := 18)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [rate,level,roof] at he ⊢
  exact he

theorem expG : Real.exp (roof-level) ∈ Icc (57/10) (58/10) := by
  have he := Arch.exp_bounds (arg := ((57/20)-(11/10))) (l := 57/10) (h := 58/10)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [rate,level,roof] at he ⊢
  exact he

theorem expL : Real.exp (rate*level) ∈ Icc (1552/1000) (155275/100000) := by
  have he := Arch.exp_bounds (arg := ((2/5)*(11/10))) (l := 1552/1000) (h := 155275/100000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [rate,level,roof] at he ⊢
  exact he

theorem expR : Real.exp (rate*roof) ∈ Icc (31267/10000) (31268/10000) := by
  have he := Arch.exp_bounds (arg := ((2/5)*(57/20))) (l := 31267/10000) (h := 31268/10000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [rate,level,roof] at he ⊢
  exact he

theorem shift_low : 81/100 ≤ shift := by
  have ha : 644/1000 ≤ weight 5 level := by
    rw [weight,neg_mul,Real.exp_neg,← one_div,div_le_div_iff₀ (by norm_num) (Real.exp_pos _)]
    change 644*Real.exp (rate*level) ≤ (1:ℝ)*1000
    exact (mul_le_mul_of_nonneg_left expL.2 (by norm_num : (0:ℝ) ≤ 644)).trans
      (by norm_num)
  have hb : weight 5 roof ≤ 32/100 := by
    rw [weight,neg_mul,Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    change (1:ℝ)*100 ≤ 32*Real.exp (rate*roof)
    exact le_trans (by norm_num : (1:ℝ)*100 ≤ 32*(31267/10000))
      (mul_le_mul_of_nonneg_left expR.1 (by norm_num))
  unfold shift height
  push_cast
  linarith only [ha,hb]

theorem cosh_small (hy : y ∈ Icc 0 level) : Real.cosh y ≤ 17/10 := by
  apply (Real.cosh_le_cosh.mpr (show |y| ≤ |level| by
    rw [abs_of_nonneg hy.1,abs_of_pos inside.1]; exact hy.2)).trans
  have h : Real.exp (-level) ≤ 1/3 := by
    rw [Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith only [expT.1]
  rw [Real.cosh_eq]
  linarith only [h,expT.2]

end
end VortexM2.Five
