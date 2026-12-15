import VortexM2.FiveExponential

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

open Probe (tax wp floor_N)

theorem positive_region (ht : gate ≤ t) (hy : 0 < y) (hne : t ≠ y)
    (hs : s ∈ Icc 0 Real.pi) (h : width ≤ s ∨ edge ≤ y) :
    0 ≤ kernelW Real.pi t s y := by
  have hc : Real.cos s ≤ (1 - Real.exp (-t))*Real.exp y/2 := by
    have hu := start ht
    rcases h with h|h
    · nlinarith [cos_small ⟨h,hs.2⟩,Real.add_one_le_exp y]
    have he := Real.sum_le_exp_of_nonneg (show 0 ≤ edge by norm_num [edge]) 4
    norm_num [edge,Finset.sum_range_succ,Nat.factorial] at he
    have he' : (4:ℝ)/5 ≤ y := h
    nlinarith [Real.exp_le_exp.mpr he', Real.cos_le_one s]
  have iden : Real.exp t * (Real.cosh y - Real.cos s) - (Real.cosh (t-y) + Real.cos s) =
      (Real.exp t + 1) * ((1-Real.exp (-t))*Real.exp y/2 - Real.cos s) := by
    rw [Real.cosh_eq,Real.cosh_eq,Real.exp_sub,Real.exp_neg (t-y),Real.exp_sub,
      Real.exp_neg,Real.exp_neg]
    field_simp
    ring
  have hn := (mul_nonneg (show 0 ≤ Real.exp t + 1 by positivity) (sub_nonneg.mpr hc))
  rw [← iden] at hn
  have hp : 0 < Real.cosh (t-y) + Real.cos s := by
    linarith [Real.neg_one_le_cos s,Real.one_lt_cosh.mpr (sub_ne_zero.mpr hne)]
  have hl := Real.log_le_log hp (sub_nonneg.mp hn)
  rw [Real.log_mul (Real.exp_pos _).ne' (show Real.cosh y - Real.cos s ≠ 0 from (kernelN_angle_pos hy.ne' s).ne'),Real.log_exp] at hl
  rw [top_eq]
  linarith

theorem point (hc : gate ≤ t) (hy : y ∈ Ioc 0 edge) (hx : 0 < x)
    (hn : x^2/2 ≤ Real.cosh y - Real.cos s) :
    4*(Real.log x-offset y) ≤ kernelW Real.pi t s y := by
  have hd : Real.cosh (t-y)+1 = (1+Real.exp (y-t))^2/(2*Real.exp (y-t)) := by
    rw [Real.cosh_eq,show t-y = -(y-t) by ring,neg_neg,Real.exp_neg]
    field_simp
    ring
  have hl := Real.log_le_log (by positivity) hn
  have hpos : 0 < Real.cosh (t-y) + Real.cos s := by
    linarith [Real.neg_one_le_cos s,Real.one_lt_cosh.mpr (show t-y ≠ 0 by have h := hy.2; unfold edge at h; unfold gate at hc; linarith)]
  have hu := Real.log_le_log hpos (add_le_add le_rfl (Real.cos_le_one s))
  rw [Real.log_div (by positivity) (by norm_num : (2:ℝ) ≠ 0),Real.log_pow] at hl
  rw [hd,Real.log_div (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at hu
  have he := exp_line hc ⟨hy.1.le,hy.2⟩
  have hh := Real.log_le_sub_one_of_pos (show 0 < 1+Real.exp (y-t) by positivity)
  push_cast at hl hu
  rw [Band.top_eq]
  linarith only [hl,hu,he,hh]

theorem tax_point (hc : gate ≤ t) (hy : y ∈ Ioc 0 edge) (hs : s ∈ Icc 0 width) :
    -kernelW Real.pi t s y ≤ tax (offset y) y s := by
  rw [tax,neg_le]
  rw [show -(4*(offset y-Real.log (max y (s/width)))) = 4*(Real.log (max y (s/width))-offset y) by ring]
  apply point hc hy (hy.1.trans_le (le_max_left _ _))
  rcases le_total y (s/width) with h|h
  · rw [max_eq_right h]
    exact (floor_N hs y).2
  rw [max_eq_left h]
  exact (floor_N hs y).1

end
end VortexM2.Five
