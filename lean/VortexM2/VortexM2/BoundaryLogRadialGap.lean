import VortexM2.BoundaryLogBands

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

theorem radial_gap (he : 0 < e) (hx : x ∈ Icc 0 (32*e)) (hy : y ∈ Ioc 0 (32*e))
    (hr : 1 ≤ R) (hg : 32*e ≤ 64*R*y) :
    x*|Real.log x-Real.log y| ≤ 32*e*(6+Real.log R) := by
  have hp := hy.1
  have hl := Real.log_nonneg hr
  have ht := zero_lt_one.trans_le hr
  rcases hx.1.eq_or_lt with h | h
  · rw [← h,zero_mul]
    positivity
  rcases le_total x y with hxy | hxy
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log h hxy)),neg_sub,
      ← Real.log_div hp.ne' h.ne']
    have hu := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hp h)) h.le
    rw [mul_sub,mul_div_cancel₀ _ h.ne',mul_one] at hu
    linarith only [hu,hy.2,h,he,mul_nonneg he.le hl]
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hp hxy)),
    ← Real.log_div h.ne' hp.ne']
  have hh := Real.log_le_log (div_pos h hp) ((div_le_iff₀ hp).mpr (hx.2.trans hg))
  rw [Real.log_mul (by norm_num) ht.ne'] at hh
  have hk : Real.log 64 ≤ 6 := by
    rw [show (64:ℝ) = 2^6 by norm_num,Real.log_pow,Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  exact (mul_le_mul_of_nonneg_left (show Real.log (x/y) ≤ 6+Real.log R by
    linarith only [hh,hk]) h.le).trans (mul_le_mul_of_nonneg_right hx.2 (by positivity))

theorem local_gap (he : 0 < e) (hz : ‖z‖ ∈ Ioc 0 (32*e)) (hv : ‖v‖ ≤ 32*e)
    (hr : 1 ≤ R) (hg : 32*e ≤ 64*R*‖z‖) :
    ‖v‖*‖Complex.log v-Complex.log z‖ ≤ 32*e*(14+Real.log R) := by
  have ha := Complex.norm_le_abs_re_add_abs_im (Complex.log v-Complex.log z)
  rw [Complex.sub_re,Complex.sub_im,Complex.log_re,Complex.log_re,Complex.log_im,
    Complex.log_im] at ha
  have hb : |v.arg-z.arg| ≤ 8 := (abs_sub _ _).trans
    ((add_le_add (Complex.abs_arg_le_pi _) (Complex.abs_arg_le_pi _)).trans
      (by linarith only [Real.pi_lt_four]))
  refine (mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans ?_
  rw [mul_add]
  linarith only [radial_gap he ⟨norm_nonneg v,hv⟩ hz hr hg,
    mul_le_mul hv hb (abs_nonneg _) (by positivity : 0 ≤ 32*e)]

end
end VortexM2.BoundaryLog
