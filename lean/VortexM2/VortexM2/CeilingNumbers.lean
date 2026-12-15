import VortexM2.CeilingVertical

open Set MeasureTheory Filter
namespace VortexM2.Ceiling
open Sector Scalar
noncomputable section
variable {d t y s r a b v x z u p q k w : ℝ}

theorem base_drop (ht : t ≤ 16/5) : 1-Real.exp (-(t/4)) ≤ 552/1000 := by
  have h : Real.exp (4/5) ≤ 223/100 := by
    have h' := Real.exp_bound' (x := (4/5:ℝ)) (by norm_num) (by norm_num) (n := 7) (by norm_num)
    norm_num [Finset.sum_range_succ,Nat.factorial] at h'
    linarith
  have h' := (Real.exp_le_exp.mpr (show t/4 ≤ 4/5 by linarith)).trans h
  have hx := inv_anti₀ (Real.exp_pos _) h'
  rw [Real.exp_neg]
  norm_num at hx
  linarith only [hx]

theorem base_log : 135/100 ≤ Real.log (Real.pi/(4/5)) := by
  have he : Real.exp (35/100) ≤ 142/100 := by
    have h := Real.exp_bound' (x := (35/100:ℝ)) (by norm_num) (by norm_num)
      (n := 6) (by norm_num)
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith
  apply (Real.le_log_iff_exp_le (by positivity)).mpr
  rw [show (135/100:ℝ) = 1+35/100 by norm_num,Real.exp_add]
  exact (mul_le_mul Wall.exp_one he (Real.exp_pos _).le (by norm_num)).trans
    (by linarith [Real.pi_gt_d2])

theorem log_trick (hd : 0 < d) (ht : 0 < t) :
    t*(Real.log (2*d)-Real.log t) ≤ 738/1000*d := by
  have h : 2*d/Real.exp 1 ≤ 738/1000*d := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    linarith only [mul_le_mul_of_nonneg_right Real.exp_one_gt_d9.le hd.le,hd]
  have he := Tip.tangent (show 0 < 2*d/Real.exp 1 by positivity) ht
  rw [Real.log_div (by positivity) (Real.exp_pos _).ne',Real.log_exp] at he
  linarith only [he,h]

theorem scaled (hd : d ∈ Ioc 0 Real.pi) (ht : t ∈ Ioc 0 (2*d)) :
    2*t*Real.log (Real.pi/(t/4)) + 24/1000*t ≤
      4*d*(endpointWeight d-1/4) := by
  have hp := hd.1
  have ht' := ht.1
  have h : Real.log (Real.pi/(t/4)) =
      Real.log (Real.pi/d) + (Real.log (4*d) - Real.log t) := by
    rw [Real.log_div Real.pi_pos.ne' (by positivity),Real.log_div Real.pi_pos.ne' hp.ne',
      Real.log_div ht'.ne' (by norm_num),Real.log_mul (by norm_num) hp.ne']
    ring
  rw [h,endpointWeight]
  have hx := Real.log_nonneg ((one_le_div hp).mpr hd.2)
  have hh := log_trick (d := 2*d) (by positivity) ht'
  rw [show 2*(2*d) = 4*d by ring] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right ht.2 hx,ht.2]

end
end VortexM2.Ceiling
