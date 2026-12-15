import VortexM2.ArchHigh
import VortexM2.CeilingRefund

open Set MeasureTheory Filter
namespace VortexM2.Probe
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

def CostOK (t c : ℝ) : Prop := 12/5 ≤ t ∧ 0 ≤ c ∧ Real.exp (1-t) ≤ c

theorem fee1 (ht : 12/5 ≤ t) : CostOK t (1/4) := by
  refine ⟨ht,by norm_num,?_⟩
  apply (Real.exp_le_exp.mpr (show 1-t ≤ -(7/5) by linarith)).trans
  rw [Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 7/5 by norm_num) 6
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

theorem fee2 (ht : 4 ≤ t) : CostOK t (1/16) := by
  refine ⟨by linarith,by norm_num,?_⟩
  apply (Real.exp_le_exp.mpr (show 1-t ≤ -3 by linarith)).trans
  rw [Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 3 by norm_num) 6
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

theorem positive_region (ht : 12/5 ≤ t) (hy : 0 < y) (hne : t ≠ y)
    (hs : s ∈ Icc 0 Real.pi) (h : width ≤ s ∨ 1 ≤ y) :
    0 ≤ kernelW Real.pi t s y := by
  have hc : Real.cos s ≤ (1 - Real.exp (-t))*Real.exp y/2 := by
    have hu := exp_small (x := -t) (by linarith)
    rcases h with h|h
    · nlinarith [cos_small ⟨h,hs.2⟩,Real.add_one_le_exp y]
    have he := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1 by norm_num) 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at he
    nlinarith [Real.exp_le_exp.mpr h, Real.cos_le_one s]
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

theorem wp : 0 < width := by unfold width; positivity

theorem angle_margin (hs : s ∈ Icc 0 width) : s/width ≤ 2*Real.sin (s/2) := by
  have he : s/width ≤ 9/10*s := by
    rw [div_le_iff₀ wp,width]
    linarith only [mul_le_mul_of_nonneg_left Real.pi_gt_three.le hs.1,hs.1]
  have hu : s/2 ≤ 3/5 := by
    have h := hs.2
    unfold width at h
    linarith [Real.pi_lt_d2]
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg hs.1 two_pos.le) hu 2) hs.1
  linarith only [h,hs.1,he,sin_cubic_lower (div_nonneg hs.1 two_pos.le)]

theorem floor_N (hs : s ∈ Icc 0 width) (y : ℝ) :
    y^2/2 ≤ Real.cosh y - Real.cos s ∧ (s/width)^2/2 ≤ Real.cosh y - Real.cos s := by
  have hh := Ceiling.gap_eq s
  unfold Ceiling.gap at hh
  exact ⟨(Wedge.cosh_low y).trans (sub_le_sub_left (Real.cos_le_one s) _),by
    linarith only [hh,Real.one_le_cosh y,
      pow_le_pow_left₀ (div_nonneg hs.1 wp.le) (angle_margin hs) 2]⟩

theorem point (hc : CostOK t c) (hy : y ∈ Ioc 0 1) (hx : 0 < x)
    (hn : x^2/2 ≤ Real.cosh y - Real.cos s) :
    4*(Real.log x-c) ≤ kernelW Real.pi t s y := by
  have hd : Real.cosh (t-y)+1 = (1+Real.exp (y-t))^2/(2*Real.exp (y-t)) := by
    rw [Real.cosh_eq,show t-y = -(y-t) by ring,neg_neg,Real.exp_neg]
    field_simp
    ring
  have hl := Real.log_le_log (by positivity) hn
  have hpos : 0 < Real.cosh (t-y) + Real.cos s := by
    linarith [Real.neg_one_le_cos s,Real.one_lt_cosh.mpr (show t-y ≠ 0 by linarith [hy.2,hc.1])]
  have hu := Real.log_le_log hpos (add_le_add le_rfl (Real.cos_le_one s))
  rw [Real.log_div (by positivity) (by norm_num : (2:ℝ) ≠ 0),Real.log_pow] at hl
  rw [hd,Real.log_div (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at hu
  have he := (Real.exp_le_exp.mpr (sub_le_sub_right hy.2 t)).trans hc.2.2
  have hh := Real.log_le_sub_one_of_pos (show 0 < 1+Real.exp (y-t) by positivity)
  push_cast at hl hu
  rw [Band.top_eq]
  linarith only [hl,hu,he,hh,hy.1]

end
end VortexM2.Probe
