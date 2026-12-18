import VortexM2.CrownDensity

open Set MeasureTheory Filter
namespace VortexM2.Crown
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u : ℂ}

theorem cap_integral (hd : 0 < d) :
    (∫ s in (0:ℝ)..pad d, cap d s) ≤ 384*74/2^80 := by
  have h0 : IntervalIntegrable (fun _ => 15+Real.log (2*d)) volume 0 (pad d) :=
    continuous_const.intervalIntegrable _ _
  unfold cap
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub h0
    intervalIntegral.intervalIntegrable_log',integral_log_from_zero,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  have hh : Real.log (2*d)-Real.log (pad d) ≤ 58 := by
    rw [pad,Real.log_div hd.ne' (by norm_num),Real.log_mul (by norm_num) hd.ne',
      Real.log_pow,Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  calc
    _ = 384/2^80*(16+(Real.log (2*d)-Real.log (pad d))) := by
      set l := Real.log (pad d)
      unfold pad
      field_simp
      ring
    _ ≤ 384/2^80*74 := mul_le_mul_of_nonneg_left (by linarith only [hh]) (by positivity)
    _ = _ := by ring

theorem origin_cost (hm : m ∈ Icc 2 3) (hf : Bridge.Frame P F y) (hd : d ∈ Ioc 0 Real.pi) :
    |∫ s in (0:ℝ)..pad d, shortDensity m F d s| ≤ 384*74/2^80 := by
  have ht := trim hd
  have hi : IntervalIntegrable (cap d) volume 0 (pad d) :=
    ((continuous_const.intervalIntegrable _ _).sub
      intervalIntegral.intervalIntegrable_log').const_mul _
  refine le_trans ?_ (cap_integral hd.1)
  rw [← Real.norm_eq_abs,intervalIntegral.integral_of_le ht.first.le,
    intervalIntegral.integral_of_le ht.first.le]
  apply norm_integral_le_of_norm_le hi.1
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with s hs
  have h := hs.2.trans (ht.apart.le.trans ht.left.le)
  rw [Real.norm_eq_abs]
  exact sharp_bound hm hf hd ⟨hs.1,h.trans hd.2⟩ (by linarith only [h,hd.1])

theorem middle (hm : m ∈ Icc 2 3) (hf : Bridge.Frame P F y) (hd : d ∈ Ioc 0 Real.pi)
    (hs : s ∈ Icc (low d) (high d)) :
    |shortDensity m F d s| ≤ 6912/d := by
  have ht := trim hd
  have hp := (ht.first.trans ht.apart).trans_le hs.1
  have hq := hs.2.trans (min_le_left (d+pad d) Real.pi)
  have ha := pad_half hd.1
  have hb : d/2 ≤ s := (show d/2 ≤ low d by unfold low;linarith only [ha]).trans hs.1
  refine (sharp_bound hm hf hd ⟨hp,hs.2.trans (ht.inside.trans ht.phase)⟩
    (by linarith only [hq,ha,hd.1])).trans ?_
  have h : Real.log (2*d/s) ≤ 3 := by
    have hd' := hd.1
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans
      (by have hx : 2*d/s ≤ 4 := (div_le_iff₀ hp).mpr (by linarith only [hb])
          linarith only [hx])
  have hd' := hd.1
  rw [cap,add_sub_assoc,← Real.log_div (by positivity : 2*d ≠ 0) hp.ne']
  exact (mul_le_mul_of_nonneg_left (by linarith only [h] : 15+Real.log (2*d/s) ≤ 18)
    (by positivity : (0:ℝ) ≤ 384/d)).trans_eq (by ring)

theorem diagonal_cost (hm : m ∈ Icc 2 3) (hf : Bridge.Frame P F y) (hd : d ∈ Ioc 0 Real.pi) :
    |∫ s in low d..high d, shortDensity m F d s| ≤ 13824/2^80 := by
  have ht := trim hd
  have hp := (ht.first.trans ht.apart).le
  have hl := ht.left.le.trans ht.right
  have hi := short_i hm.1 hf hd hp hl ht.inside
  refine (intervalIntegral.abs_integral_le_integral_abs hl).trans ?_
  refine (intervalIntegral.integral_mono_on hl hi.abs
    (continuous_const.intervalIntegrable _ _) (fun _ hs => middle hm hf hd hs)).trans ?_
  rw [intervalIntegral.integral_const,smul_eq_mul]
  have hd' := hd.1
  have hh : high d-low d ≤ 2*pad d := by
    rw [low]
    linarith only [show high d ≤ d+pad d from min_le_left _ _]
  refine (mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 6912/d)).trans ?_
  rw [pad]
  exact le_of_eq (by field_simp;ring)


theorem removed_cost (hm : m ∈ Icc 2 3) (hf : Bridge.Frame P F M) (hd : d ∈ Ioc 0 Real.pi) :
    |short m F d-trimmed m F d| ≤ 35/10^21 := by
  rw [remove_eq hm.1 hf hd]
  exact (abs_add_le _ _).trans
    ((add_le_add (origin_cost hm hf hd) (diagonal_cost hm hf hd)).trans (by norm_num))

end
end VortexM2.Crown
