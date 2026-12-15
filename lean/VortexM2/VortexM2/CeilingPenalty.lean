import VortexM2.CeilingFloor

open Set MeasureTheory Filter
namespace VortexM2.Ceiling
open Sector Scalar
noncomputable section
variable {d t y s r a b v x z u p q k w : ℝ}

def penalty (a s : ℝ) :=
  (Ioc 0 a).indicator (fun _ => (3:ℝ)) s + refund a s +
  (Ioc a Real.pi).indicator (fun x => 3*a*x⁻¹) s

theorem small_log (hu : u ∈ Icc 0 1) : 2*Real.log (1+3*u^2) ≤ 3*u := by
  have hp := hu.1
  have he := Real.sum_le_exp_of_nonneg (show 0 ≤ 3*u/2 by positivity) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have hh : 1+3*u^2 ≤ Real.exp (3*u/2) := by
    linarith only [he,mul_nonneg (sub_nonneg.mpr hu.2) hp,
      mul_nonneg hp (sq_nonneg (1-u)),hp]
  linarith only [(Real.log_le_iff_le_exp (by positivity : 0 < 1+3*u^2)).mpr hh]

theorem pay (ha : 0 < a) (hs : s ∈ Ioc 0 Real.pi) :
    2*Real.log (1+3*(a/s)^2) ≤ penalty a s := by
  have hp := hs.1
  unfold penalty refund
  rcases le_or_gt s a with h|h
  · rw [indicator_of_mem (show s ∈ Ioc 0 a from ⟨hp,h⟩),
      indicator_of_mem (show s ∈ Ioc 0 a from ⟨hp,h⟩),
      indicator_of_not_mem (show s ∉ Ioc a Real.pi from fun e => e.1.not_le h)]
    have hx : 1 ≤ (a/s)^2 := one_le_pow₀ ((one_le_div hp).mpr h)
    have he := Real.log_le_log (show 0 < 1+3*(a/s)^2 by positivity)
      (show 1+3*(a/s)^2 ≤ 2^2*(a/s)^2 by linarith)
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      Real.log_div ha.ne' hp.ne'] at he
    push_cast at he
    linarith only [he,Real.log_two_lt_d9]
  rw [indicator_of_not_mem (show s ∉ Ioc 0 a from fun e => h.not_le e.2),
    indicator_of_not_mem (show s ∉ Ioc 0 a from fun e => h.not_le e.2),
    indicator_of_mem (show s ∈ Ioc a Real.pi from ⟨h,hs.2⟩),zero_add,zero_add]
  rw [mul_assoc,← div_eq_mul_inv]
  exact small_log ⟨(div_pos ha hp).le,(div_le_one hp).mpr h.le⟩

theorem penalty_point (hd : d ∈ Ioc 0 Real.pi) (hs : Regular d s) :
    -penalty (min d 1) s ≤ Corner.J d s := by
  let r := 1+3*(min d 1/s)^2
  have hp : 1 ≤ r := le_add_of_nonneg_right (by positivity)
  have ha := lower_log hd hs (old d) (old s) (zero_lt_one.trans_le hp) (cmp_avg hd hs.1)
  have he := Real.log_nonneg hp
  unfold Corner.J
  linarith only [mul_le_mul_of_nonneg_left ha (Vertical.wpos 2 (old s)).le,
    mul_le_mul_of_nonneg_right (weight_le 2 (Corner.size hs.1).1) he,
    pay (lt_min hd.1 zero_lt_one) hs.1]

end
end VortexM2.Ceiling
