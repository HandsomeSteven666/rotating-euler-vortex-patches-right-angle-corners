import VortexM2.CornerDiagonal

open Set MeasureTheory Filter
namespace VortexM2.Corner
open Sector Scalar
noncomputable section
variable {d t y s x a b z : ℝ}

theorem stop_zone : stop ∈ Zone := ⟨by unfold stop; positivity,le_rfl⟩

theorem log_two_phase : centerZ stop ∈ Icc (10/461:ℝ) (1/45) := by
  have hs := Arc.phase (inner stop_zone)
  have ht := (Wall.arg hs).2.trans (by linarith [hs.1] : (2:ℝ)/3*stop ≤ stop)
  have hb := (Real.log_le_log (Wall.arg hs).1 ht).trans (log_d stop_zone)
  have hA := Wall.qfrac hs.1.le (r := 9/10) (by linarith [Real.pi_gt_three,small stop_zone])
  have hl : stop/2 ≤ centerArg stop := by
    rw [centerArg,le_div_iff₀ Real.pi_pos]
    linarith only [hA,hs.1,mul_le_mul_of_nonneg_left Real.pi_lt_d2.le hs.1.le]
  have h := Real.log_le_log (half_pos hs.1) hl
  rw [Real.log_div hs.1.ne' (by norm_num)] at h
  have he : Real.log stop = -64*Real.log 2 := by rw [stop,Real.log_zpow]; norm_num
  rw [centerZ,if_neg hs.1.ne',← one_div]
  exact ⟨(le_div_iff₀ (by linarith : 0 < 1-Real.log (centerArg stop))).mpr
    (by linarith only [he,h,Real.log_two_lt_d9]),one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem log_two_other : centerZ (1/10000) ∈ Icc (10/107:ℝ) (2/21) := by
  have hd : 1/10000 ∈ Ioc (0:ℝ) Real.pi := Arc.phase ⟨by norm_num,le_rfl⟩
  have ha := Wall.qfrac hd.1.le (r := 99/100) (by linarith [Real.pi_gt_three])
  have he : 16000 ≤ Real.exp (97/10) := by
    have h : 2718/1000 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hu : 2 ≤ Real.exp (7/10) :=
      (Real.log_le_iff_le_exp (by norm_num)).mp (by linarith [Real.log_two_lt_d9])
    rw [show (97/10:ℝ) = (9:ℕ)*1+7/10 by norm_num,Real.exp_add,Real.exp_nat_mul]
    exact le_trans (by norm_num : (16000:ℝ) ≤ (2718/1000)^9*2)
      (mul_le_mul (pow_le_pow_left₀ (by norm_num) h _) hu (by norm_num) (by positivity))
  have hl : -(97/10) ≤ Real.log (centerArg (1/10000)) := by
    apply (Real.le_log_iff_exp_le (centerArg_pos hd.1 hd.2)).mpr
    rw [Real.exp_neg]
    apply le_trans (inv_anti₀ (by norm_num) he)
    rw [centerArg,le_div_iff₀ Real.pi_pos]
    linarith only [ha,Real.pi_lt_d2]
  have hh : Real.exp (19/2) ≤ 15000 := by
    have h : Real.exp (1/2) ≤ 17/10 := by
      have h2 := Wall.exp_one
      rw [show (1:ℝ) = 1/2+1/2 by norm_num,Real.exp_add] at h2
      nlinarith
    rw [show (19/2:ℝ) = (9:ℕ)*1+1/2 by norm_num,Real.exp_add,Real.exp_nat_mul]
    exact (mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le Wall.exp_one _) h
      (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  have hu : Real.log (centerArg (1/10000)) ≤ -(19/2) := by
    apply (Real.log_le_iff_le_exp (centerArg_pos hd.1 hd.2)).mpr
    rw [Real.exp_neg]
    exact le_trans (by linarith only [(Wall.arg hd).2] : centerArg (1/10000) ≤ 15000⁻¹)
      (inv_anti₀ (Real.exp_pos _) hh)
  rw [centerZ,if_neg hd.1.ne',← one_div]
  have hp : 0 < 1-Real.log (centerArg (1/10000)) := by linarith
  exact ⟨(le_div_iff₀ hp).mpr (by linarith),(div_le_iff₀ hp).mpr (by linarith)⟩

end
end VortexM2.Corner
