import VortexM2.TailMoments

open Set MeasureTheory Filter
namespace VortexM2.Tail
noncomputable section
open Sector Axis
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}

variable {G : ℝ → ℝ} {Y : ℝ}

theorem base_bound (m : ℕ) (hs : s ∈ Ioc 0 Real.pi) (hb : b ∈ Icc 0 (5*s)) :
    |base m s b| ≤ 70 := by
  have he := integrated hb.1 hb.2 hs.1 (fun y => weight m y * kernelU s y)
    (by positivity) (fun _ hy => hu hs hy.1.le)
  rw [Real.norm_eq_abs] at he
  exact he.trans (by linarith only [Real.pi_lt_four])

theorem edge_bound (m : ℕ) (hs : s ∈ Icc r Real.pi) (hr : 0 < r) (hb : 0 ≤ b) :
    |edge m s b| ≤ 18/r := by
  have hp := hr.trans_le hs.1
  rw [edge,le_div_iff₀ hr,mul_comm]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hr.le).trans ?_
  have he := hu (m:=m) ⟨hp,hs.2⟩ hb
  rw [abs_one,mass]
  linarith only [he,mul_le_mul_of_nonneg_right hs.1 (abs_nonneg (weight m b * kernelU s b)),
    hs.1,hs.2,Real.pi_lt_four]

theorem bounds (m : ℕ) (hG : Measurable G) (hc : Cap G Y 5) (hr : r ∈ Ioc 0 Real.pi) :
    |momentA m G r| ≤ 280 ∧ |momentB m G r| ≤ 72/r := by
  have hp := hr.1
  have hx (s : ℝ) (hs : s ∈ Icc r Real.pi) := hc s ⟨hp.trans_le hs.1,hs.2⟩
  constructor
  · rw [momentA]
    refine (intervalIntegral.abs_integral_le_integral_abs hr.2).trans ?_
    refine (intervalIntegral.integral_mono_on hr.2 (base_i m hG hc hr).abs
      ((continuous_const (y:=(70:ℝ))).intervalIntegrable _ _)
      (fun s hs => base_bound m ⟨hp.trans_le hs.1,hs.2⟩ ⟨(hx s hs).1,(hx s hs).2.2⟩)).trans ?_
    rw [intervalIntegral.integral_const,smul_eq_mul]
    linarith only [hp,Real.pi_lt_four]
  rw [momentB]
  refine (intervalIntegral.abs_integral_le_integral_abs hr.2).trans ?_
  refine (intervalIntegral.integral_mono_on hr.2 (edge_i m hG hc hr).abs
    ((continuous_const (y:=18/r)).intervalIntegrable _ _)
    (fun s hs => edge_bound m hs hp (hx s hs).1)).trans ?_
  rw [intervalIntegral.integral_const,smul_eq_mul,← mul_div_assoc,div_le_div_iff_of_pos_right hp]
  linarith only [hp,Real.pi_lt_four]

end
end VortexM2.Tail
