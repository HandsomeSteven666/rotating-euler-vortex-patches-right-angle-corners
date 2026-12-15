import VortexM2.RimMiddle

open Set MeasureTheory Filter
namespace VortexM2.Rim
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth
open Five (logs)

theorem ratio_end (hs : Edge s) (hy : y ∈ Icc high roof) :
    Real.cosh (low-y)-49/50 ≤ 9/25 * kernelN s y := by
  have he : Real.cosh (low-y) =
      Real.exp (-low)*Real.cosh y + Real.sinh low*Real.exp (-y) := by
    rw [Real.cosh_sub,show Real.exp (-low) = Real.cosh low - Real.sinh low by
        rw [Real.cosh_eq,Real.sinh_eq];ring,
      show Real.exp (-y) = Real.cosh y - Real.sinh y by rw [Real.cosh_eq,Real.sinh_eq];ring]
    ring
  have ha : Real.exp (-low) ≤ 13/25 := by
    rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
    unfold low
    linarith only [exp3.1]
  have hb : Real.sinh low ≤ 18/25 := by
    unfold low
    linarith only [(cosh_bounds (by norm_num) exp3).2.2]
  have hc : Real.exp (-y) ≤ 7/20 := by
    apply (Real.exp_le_exp.mpr (neg_le_neg hy.1)).trans
    rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos high),
      show high = 8/15 + 8/15 by norm_num [high],Real.exp_add]
    linarith only [mul_self_le_mul_self (by norm_num) exp6.1]
  have hd := cosh5 (show |y| ≤ roof by
    rw [abs_of_nonneg ((by norm_num [high] : 0 ≤ high).trans hy.1)];exact hy.2)
  rw [he,kernelN]
  linarith only [mul_le_mul_of_nonneg_right ha (Real.cosh_pos y).le,
    mul_le_mul hb hc (Real.exp_pos _).le (by norm_num),hd,cos_edge hs]

theorem price : 2/3 + Real.log (9/25) + Real.log (21/20) - Real.log (1/2) ≤ 2/5 := by
  have he : Real.exp (4/15) ∈ Icc (13/10) (131/100) := by
    simpa using Arch.exp_bounds (arg := 4/15) (l := 13/10) (h := 131/100)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hh : 4/15 + Real.log (9/25) + Real.log (21/20) ≤ Real.log (1/2) := by
    rw [← Real.exp_le_exp,Real.exp_add,Real.exp_add,Real.exp_log (by norm_num),
      Real.exp_log (by norm_num),Real.exp_log (by norm_num)]
    linarith only [he.2]
  linarith only [hh]

theorem point_last (ha : Edge a) (hb : Edge b) (hs : Edge s) (hy : RegularY y) (hx : high ≤ y) :
    Q a b y s ≤ 2/5 - 2*Real.log (roof-y) := by
  have hv := sub_pos.mpr hy.2.1
  have hl := (paired_edge ha hs (sub_ne_zero.mpr hy.2.2.1)).trans
    (Real.log_le_log (by linarith [Real.one_le_cosh (low-y)]) (ratio_end hs ⟨hx,hy.2.1.le⟩))
  rw [Real.log_mul (by norm_num) (kernelN_angle_pos hy.1.ne' s).ne'] at hl
  have h := hy.2.1
  have hu := paired_cap hb hs (sub_ne_zero.mpr hy.2.2.2) (cosh4
    (show |high-y| ≤ 4/3 by
      rw [abs_of_nonpos (sub_nonpos.mpr hx)]
      unfold roof at h
      unfold high
      linarith))
  rw [show (203:ℝ)/100-49/50=21/20 by norm_num] at hu
  have hc : (1:ℝ)/2*(roof-y)^2 ≤ Real.cosh (roof-y)+Real.cos s := by
    linarith only [quadratic hv.le,Real.neg_one_le_cos s]
  have hd := Real.log_le_log (by positivity) hc
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hd
  push_cast at hd
  unfold Q
  linarith only [hl,hu,hd,price]

end
end VortexM2.Rim
