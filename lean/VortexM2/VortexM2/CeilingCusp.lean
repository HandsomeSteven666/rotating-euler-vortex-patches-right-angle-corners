import VortexM2.CeilingLocal

open Set MeasureTheory Filter
namespace VortexM2.Ceiling
open Sector Scalar
noncomputable section
variable {d t y s r a b v x z u p q k w : ℝ}

def cusp (d s : ℝ) :=
  4*(Real.log s - Real.log (2*d)) - 192/100*(Real.log (s-d) - Real.log d)
    + 154/100 - (688/1000/d^2)*s^2 + (552/1000/d)*s

theorem cusp_le (hd : d ∈ Zone) (hs : Regular d s)
    (hu : s ≤ 2*d) :
    cusp d s ≤ weight 2 (old s)*Tip.delta d (old d) s (old s) := by
  have hp := hd.1
  have hq := hs.1.1
  have hi := local_cosh hd hs hu
  have ha := local_N (show s ∈ Ioc 0 (1/50) from ⟨hq,by linarith [hd.2]⟩)
  have hb := local_P hd hs hi
  have he := local_Q hd hs hi
  have hδ : 4*(Real.log s - Real.log (2*d)) - 2*(Real.log (s-d) - Real.log d)
      + 1605/1000 - (688/1000)*(s/d)^2 + 576/1000*(s/d) ≤ Tip.delta d (old d) s (old s) := by
    rw [Real.log_mul (by norm_num) hp.ne',Tip.delta,kernelW]
    linarith only [ha,hb,he,Real.log_two_gt_d9,sq_nonneg (s/d)]
  have h1 := sub_nonpos.mpr (Real.log_le_log hq hu)
  have h2 : Real.log (s-d)-Real.log d ≤ 0 := by
    rw [← Real.log_abs (s-d)]
    exact sub_nonpos.mpr (Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr hs.2.1))
      (abs_le.mpr ⟨by linarith,by linarith⟩))
  have hw := weight_le 2 (Corner.size hs.1).1
  have hl : 96/100 ≤ weight 2 (old s) := by
    rw [weight_two]
    linarith only [Real.add_one_le_exp (-(old s)),(Corner.size hs.1).2.1,hu,hd.2]
  have hx : 0 ≤ weight 2 (old s) := (Real.exp_pos _).le
  unfold cusp
  rw [show 688/1000/d^2*s^2 = 688/1000*(s/d)^2 by rw [div_pow]; ring,
    show 552/1000/d*s = 552/1000*(s/d) by ring]
  linarith only [mul_le_mul_of_nonneg_left hδ hx,
    mul_le_mul_of_nonpos_right hw h1,mul_le_mul_of_nonpos_right hl h2,hl,
    mul_le_mul_of_nonneg_right hw (sq_nonneg (s/d)),
    mul_le_mul_of_nonneg_right hl (div_pos hq hp).le,(div_pos hq hp).le]

theorem price_cusp (hd : 0 < d) :
    IntervalIntegrable (cusp d) volume 0 (2*d) ∧
    (∫ s in (0:ℝ)..(2*d), cusp d s) = -(679/375)*d := by
  have hk (k : ℝ) : IntervalIntegrable (fun _ => k) volume 0 (2*d) :=
    continuous_const.intervalIntegrable _ _
  have hi := (intervalIntegral.intervalIntegrable_log'.sub (hk (Real.log (2*d)))).const_mul (4:ℝ)
  have hj := ((log_shift_intervalIntegrable d 0 (2*d)).sub (hk (Real.log d))).const_mul (192/100:ℝ)
  have ha := hk (154/100)
  have hb := ((continuous_pow 2).intervalIntegrable (μ := volume) 0 (2*d)).const_mul (688/1000/d^2)
  have hc := ((show Continuous (fun s : ℝ => s) from continuous_id).intervalIntegrable (μ := volume) 0 (2*d)).const_mul (552/1000/d)
  refine ⟨(((hi.sub hj).add ha).sub hb).add hc,?_⟩
  unfold cusp
  rw [intervalIntegral.integral_add (((hi.sub hj).add ha).sub hb) hc,
    intervalIntegral.integral_sub ((hi.sub hj).add ha) hb,
    intervalIntegral.integral_add (hi.sub hj) ha,intervalIntegral.integral_sub hi hj,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_log' (hk _),
    intervalIntegral.integral_sub (log_shift_intervalIntegrable _ _ _) (hk _),
    intervalIntegral.integral_comp_sub_right Real.log,zero_sub,show 2*d-d=d by ring,
    integral_log,integral_log,Real.log_neg_eq_log,integral_pow,integral_id,
    intervalIntegral.integral_const,intervalIntegral.integral_const,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  norm_num
  field_simp
  ring

end
end VortexM2.Ceiling
