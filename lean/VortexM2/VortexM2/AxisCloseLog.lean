import VortexM2.AxisClose

open Set MeasureTheory Filter
namespace VortexM2.Axis
noncomputable section
open Sector
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

theorem log_const : Real.log (16/5) ≤ 6/5 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have he := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 6/5 by norm_num) 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  linarith only [he]

theorem upper (h : Close d s t y) :
    kernelW d t s y ≤ 5/2+2*(Real.log d-Real.log (s-d)) := by
  have hs := h.hs
  have hd := h.hp
  have hn := Real.log_le_log ((show 0 < 95/100*s^2 by positivity).trans_le h.num.1) h.num.2
  have hm := sub_ne_zero.mpr h.ne
  have ha := Real.log_le_log (mul_pos (by norm_num) (sq_pos_of_ne_zero hm)) h.dm.1
  have hb := Real.log_le_log (by positivity) h.dp.1
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) hd.ne',
    Real.log_mul (by norm_num) (by norm_num)] at hn
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ hm),Real.log_pow,Nat.cast_ofNat] at ha
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Nat.cast_ofNat] at hb
  rw [kernelW]
  linarith only [hn,ha,hb,log_const,h.tu]

theorem lower (h : Close d s t y) :
    -(5/2 + 4*(Real.log (max s d)-Real.log s)) ≤ kernelW d t s y := by
  have hs := h.hs
  have hd := h.hp
  have hm := sub_ne_zero.mpr h.ne
  have hn := Real.log_le_log (by positivity) h.num.1
  have ha := Real.log_le_log ((mul_pos (by norm_num) (sq_pos_of_ne_zero hm)).trans_le h.dm.1) h.dm.2
  have hb := Real.log_le_log ((show 0 < 49/100*(s+d)^2 by positivity).trans_le h.dp.1) h.dp.2
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Nat.cast_ofNat] at hn
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow,Nat.cast_ofNat] at ha hb
  rw [kernelW]
  linarith only [hn,ha,hb,h.t0,log_const,Real.log_le_log (by norm_num : (0:ℝ)<3)
    (by norm_num : (3:ℝ)≤16/5)]

end
end VortexM2.Axis
