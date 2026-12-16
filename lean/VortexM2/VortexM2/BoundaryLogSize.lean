import VortexM2.BoundaryLogSeries

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}


open scoped ComplexConjugate

variable {u : ℂ}

theorem coeff (h : Small u c r) (hc : ‖c‖ = 1) (hu : ‖u‖ ≤ 1) (hr : r ∈ Icc (0:ℝ) 1) :
    ‖(r:ℂ)^2-(u*c)^2‖ ≤ 3*‖(r:ℂ)-c‖ := by
  have he : (r:ℂ)-u*c = ((r:ℂ)-c)*(1+ratio u c r) := by
    rw [mul_add,mul_one,factor_ratio h]
    ring
  have hh : ‖(r:ℂ)+u*c‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,hc,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr.1]
    linarith only [hr.2,hu]
  have hj : ‖1+ratio u c r‖ ≤ 3/2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    linarith only [h.size]
  rw [sq_sub_sq,norm_mul,he,norm_mul]
  refine (mul_le_mul hh (mul_le_mul_of_nonneg_left hj (norm_nonneg _))
    (by positivity) (by norm_num)).trans ?_
  exact le_of_eq (by ring)

theorem piece_error (h : Small u c r) (hc : ‖c‖ = 1) (hu : ‖u‖ ≤ 1) (hr : r ∈ Icc (0:ℝ) 1)
    (n : ℕ) :
    ‖piece u c r-series n u c r‖ ≤ 3*‖1-u‖^2/‖(r:ℂ)-c‖*(1/4:ℝ)^n := by
  rw [remove h n,norm_mul]
  refine (mul_le_mul (coeff h hc hu hr) (log_error h.size n) (norm_nonneg _) (by positivity)).trans ?_
  rw [ratio,norm_div,norm_mul,hc,mul_one]
  have hp := norm_pos_iff.mpr h.ne
  exact le_of_eq (by field_simp;ring)

end
end VortexM2.BoundaryLog
