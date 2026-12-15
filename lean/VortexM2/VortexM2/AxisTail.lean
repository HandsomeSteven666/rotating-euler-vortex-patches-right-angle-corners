import VortexM2.AxisColumn
import VortexM2.TipIntegrals

open Set MeasureTheory Filter
namespace VortexM2.Axis
noncomputable section
open Sector
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

theorem column_integral (d a b : ℝ) (hd : 0 ≤ d) (hb : 0 ≤ b) (hu : 0 < u) (hv : 0 < v) :
    IntervalIntegrable (column d a b) volume u v ∧
    (∫ s in u..v, column d a b s) ≤
      4*d^2*(v-u) + a*d^2*Real.log (v/u) + b*d^3*u⁻¹ := by
  obtain ⟨i,j,hj⟩ := Tip.powers hu hv
  have ha : IntervalIntegrable (fun _ : ℝ => 4*d^2) volume u v :=
    continuous_const.intervalIntegrable _ _
  have hc := i.const_mul (a*d^2)
  have he := j.const_mul (b*d^3)
  refine ⟨(ha.add hc).add he,?_⟩
  unfold column
  rw [intervalIntegral.integral_add (ha.add hc) he,intervalIntegral.integral_add ha hc,
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_inv_of_pos hu hv]
  linarith only [mul_le_mul_of_nonneg_left hj (show 0 ≤ b*d^3 by positivity)]

theorem first_price (hd : d ∈ Ioc 0 (1/1000000)) :
    IntervalIntegrable (column d (17/100) 5) volume (2*d) (1/100) ∧
    (∫ s in (2*d)..(1/100), column d (17/100) 5 s) ≤
       (13/5 + 17/100*endpointWeight d)*d^2 := by
  have hp := hd.1
  obtain ⟨hi,h⟩ := column_integral d (17/100) 5 hd.1.le (by norm_num)
    (by positivity : 0 < 2*d) (by norm_num : (0:ℝ)<1/100)
  have hl : Real.log (1/100/(2*d)) ≤ Real.log (Real.pi/d) := by
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ (by positivity) hp]
    linarith only [mul_le_mul_of_nonneg_right Real.pi_gt_three.le hp.le,hp]
  have he : d^3*(2*d)⁻¹ = d^2/2 := by field_simp;ring
  refine ⟨hi,h.trans ?_⟩
  unfold endpointWeight
  linarith only [he,mul_le_mul_of_nonneg_left hl (sq_nonneg d),sq_nonneg d,pow_pos hp 3]

theorem last_price (hd : d ∈ Ioc 0 (1/1000000)) :
    IntervalIntegrable (column d (11/20) 1500) volume (1/100) Real.pi ∧
    (∫ s in (1/100)..Real.pi, column d (11/20) 1500 s) ≤ 83/5*d^2 := by
  obtain ⟨hi,h⟩ := column_integral d (11/20) 1500 hd.1.le (by norm_num)
    (by norm_num : (0:ℝ)<1/100) Real.pi_pos
  have hh : Real.log (Real.pi/(1/100)) ≤ 63/10 := by
    refine (Real.log_le_log (by positivity) (show Real.pi/(1/100) ≤ (2:ℝ)^9 by
      linarith [Real.pi_lt_d2])).trans ?_
    rw [Real.log_pow,Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  refine ⟨hi,h.trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_right hd.2 (sq_nonneg d),
    mul_le_mul_of_nonneg_left hh (sq_nonneg d),mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (sq_nonneg d),
    sq_nonneg d]

end
end VortexM2.Axis
