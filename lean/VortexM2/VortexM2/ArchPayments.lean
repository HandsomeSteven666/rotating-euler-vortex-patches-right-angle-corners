import VortexM2.ArchRates

open Set MeasureTheory Filter
namespace VortexM2.Arch
open Band Sector Source Wedge
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w : ℝ} {G L U : ℝ → ℝ}

theorem debit0 : IntervalIntegrable (discounted ded0) volume 0 roof ∧
    4/5 < ∫ y in (0:ℝ)..roof, discounted ded0 y := by
  obtain ⟨i,h⟩ := pay pair0 (by unfold ded0; fun_prop) roof
  refine ⟨i,?_⟩
  have ht : prim0 (Real.exp (-roof)) ≤ 1/50 := by
    unfold prim0
    linarith only [end_weights.1,sq_nonneg (Real.exp (-roof))]
  rw [h,discounted]
  have he := mul_le_mul_of_nonneg_left ht (Vertical.wpos 8 roof).le
  norm_num [prim0] at he ⊢
  linarith only [he,end_weights.2]

theorem debit1 : IntervalIntegrable (discounted ded1) volume 0 roof ∧
    4/5 < ∫ y in (0:ℝ)..roof, discounted ded1 y := by
  obtain ⟨i,h⟩ := pay pair1 (by unfold ded1; fun_prop) roof
  refine ⟨i,?_⟩
  have ht : prim1 (Real.exp (-roof)) ≤ 1/25 := by
    unfold prim1
    linarith only [end_weights.1,sq_nonneg (Real.exp (-roof)),
      pow_le_pow_left₀ (Real.exp_pos _).le end_weights.1 3,pow_nonneg (Real.exp_pos (-roof)).le 4]
  rw [h,discounted]
  have he := mul_le_mul_of_nonneg_left ht (Vertical.wpos 8 roof).le
  norm_num [prim1] at he ⊢
  linarith only [he,end_weights.2]

theorem debit2 (x : ℝ) : IntervalIntegrable (discounted ded2) volume 0 x ∧
    (∫ y in (0:ℝ)..x, discounted ded2 y) = 1545/1000-discounted prim2 x := by
  rw [← show prim2 1 = 1545/1000 by norm_num [prim2]]
  exact pay pair2 (by unfold ded2; fun_prop) x

theorem early : 1/2 ≤ ∫ y in (0:ℝ)..1, discounted ded2 y := by
  have hu : Real.exp (-1) ∈ Icc (36/100) (37/100) := by
    rw [Real.exp_neg,← one_div,mem_Icc,le_div_iff₀ (Real.exp_pos _),div_le_iff₀ (Real.exp_pos _)]
    constructor <;> linarith [Real.exp_one_gt_d9,Real.exp_one_lt_d9]
  have hw : weight 8 1 ≤ 4/5 := by
    rw [w8,Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (1/4)]
  have hx : prim2 (Real.exp (-1)) ≤ 13/10 := by
    unfold prim2
    linarith only [hu.2,pow_le_pow_left₀ (by norm_num) hu.1 2,
      pow_le_pow_left₀ (Real.exp_pos _).le hu.2 3,pow_nonneg (Real.exp_pos (-1)).le 4]
  rw [(debit2 _).2,discounted]
  linarith only [mul_le_mul_of_nonneg_left hx (Vertical.wpos 8 1).le,hw]

theorem late : 7/5 ≤ ∫ y in (0:ℝ)..(7/2), discounted ded2 y := by
  have hu : Real.exp (-(7/2)) ≤ 1/30 := by
    rw [Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 7/2 by norm_num) 8
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith
  have hw : weight 8 (7/2) ≤ 3/5 := by
    rw [w8,Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (7/2/4)]
  have hx : prim2 (Real.exp (-(7/2))) ≤ 1/5 := by
    unfold prim2
    linarith only [hu,sq_nonneg (Real.exp (-(7/2))),
      pow_le_pow_left₀ (Real.exp_pos _).le hu 3,pow_nonneg (Real.exp_pos (-(7/2))).le 4]
  rw [(debit2 _).2,discounted]
  linarith only [mul_le_mul_of_nonneg_left hx (Vertical.wpos 8 (7/2)).le,hw]

end
end VortexM2.Arch
