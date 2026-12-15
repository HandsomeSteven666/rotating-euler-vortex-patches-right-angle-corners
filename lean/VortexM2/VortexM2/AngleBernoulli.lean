import VortexM2.AngleTaylor
import Mathlib.Data.Real.Pi.Bounds

open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2.Angle
noncomputable section
variable {d t y s r a b v x u : ℝ} {z : ℂ} {n k j : ℕ}

def scale (z : ℂ) : ℂ := z / ((2*Real.pi : ℝ) : ℂ)
def coeff (k : ℕ) : ℚ := (-1:ℚ)^k * bernoulli (2*k) / (2*k).factorial / k
def poly (n : ℕ) (z : ℂ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), (coeff k : ℝ) * (z^(2*k)).re

theorem scale_mul (z : ℂ) : (Real.pi:ℂ) * scale z = z/2 := by
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [scale,Complex.ofReal_mul,Complex.ofReal_ofNat]
  field_simp
  ring

theorem simplify_coeff (k : ℕ) (z : ℂ) :
    2*(multiplier k (scale z)*zetaTerm k) = (coeff k:ℝ) * (z^(2*k)).re := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [multiplier,coeff]
  have h : (2:ℝ)^(2*k) = 2^(2*k-1)*2 := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [multiplier,scale,div_pow,← Complex.ofReal_pow,Complex.div_ofReal_re,
    mul_pow,h,zetaTerm,coeff,pow_succ]
  push_cast
  have hp := Real.pi_pos
  field_simp
  ring

theorem log_sine (n : ℕ) (hz : ‖scale z‖^2 ≤ 1/3)
    (h0 : z ≠ 0) (hs : Complex.sin (z/2) ≠ 0) :
    |2*(Real.log ‖Complex.sin (z/2)‖ - Real.log ‖z/2‖) - poly n z| ≤
    2*(1/3:ℝ)^n := by
  have hz' : scale z ≠ 0 := div_ne_zero h0 (by exact_mod_cast (show 2*Real.pi ≠ 0 by positivity))
  have h := series_error n hz hz' (by rwa [scale_mul])
  rw [scale_mul] at h
  have he : poly n z = 2*∑ k ∈ Finset.range (n+1), multiplier k (scale z)*zetaTerm k := by
    rw [poly,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => (simplify_coeff k z).symm
  rw [he,← mul_sub,abs_mul,abs_of_pos two_pos]
  have hp : Real.pi^2 ≤ 12 := by nlinarith [Real.pi_lt_d2,Real.pi_pos]
  linarith only [h,mul_le_mul_of_nonneg_left hp (show 0 ≤ (1/3:ℝ)^n by positivity)]

end
end VortexM2.Angle
