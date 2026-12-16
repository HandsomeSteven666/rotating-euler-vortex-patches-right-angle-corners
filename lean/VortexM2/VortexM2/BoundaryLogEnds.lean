import VortexM2.BoundaryLogTrim

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

theorem major_integral (hd : 0 < d) :
    (∫ s in (0:ℝ)..pad d, major d s) ≤ 6144*83/2^80 := by
  have h0 : IntervalIntegrable (fun _ => 1+Real.log (2*d)) volume 0 (pad d) :=
    continuous_const.intervalIntegrable _ _
  unfold major
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub h0
    intervalIntegral.intervalIntegrable_log',integral_log_from_zero,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  have hh : Real.log (2*d)-Real.log (pad d) ≤ 81 := by
    rw [pad,Real.log_div hd.ne' (by norm_num),Real.log_mul (by norm_num) hd.ne',
      Real.log_pow,Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  calc
    _ = 6144/2^80*(2+(Real.log (2*d)-Real.log (pad d))) := by
      set l := Real.log (pad d)
      unfold pad
      field_simp
      ring
    _ ≤ 6144/2^80*83 := mul_le_mul_of_nonneg_left (by linarith only [hh]) (by positivity)
    _ = _ := by ring

theorem origin (hm : m ∈ Icc 2 3) (hf : Bridge.Frame P F y) (hd : d ∈ Ioc 0 Real.pi) :
    |∫ s in (0:ℝ)..pad d, shortDensity m F d s| ≤ 6144*83/2^80 := by
  have ht := trim hd
  have hi : IntervalIntegrable (major d) volume 0 (pad d) :=
    ((continuous_const.intervalIntegrable _ _).sub
      intervalIntegral.intervalIntegrable_log').const_mul _
  refine le_trans ?_ (major_integral hd.1)
  rw [← Real.norm_eq_abs,intervalIntegral.integral_of_le ht.first.le,
    intervalIntegral.integral_of_le ht.first.le]
  apply norm_integral_le_of_norm_le hi.1
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with s hs
  have h := hs.2.trans (ht.apart.le.trans ht.left.le)
  rw [Real.norm_eq_abs]
  exact short_bound hm hf hd ⟨hs.1,h.trans hd.2⟩ (by linarith only [h,hd.1])

end
end VortexM2.BoundaryLog
