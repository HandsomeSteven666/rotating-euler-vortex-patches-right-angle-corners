import VortexM2.BoundaryLogMotion
import VortexM2.EndpointBounds

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}


open scoped ComplexConjugate

theorem chord (s : ℝ) : ‖1-polarUnit s‖^2 = 2*(1-Real.cos s) := by
  have h := norm_sq_one_sub_polar 1 s
  rw [Complex.ofReal_one,one_mul] at h
  linarith only [h]

theorem chord_lower (hs : s ∈ Ioc 0 Real.pi) : s/2 ≤ ‖1-polarUnit s‖ := by
  have h : 1/8 ≤ 2/Real.pi^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 2]
  have he := kernelN_angular_minorant (y:=0) (by rw [abs_of_pos hs.1]; exact hs.2 : |s| ≤ Real.pi)
  rw [kernelN,Real.cosh_zero] at he
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [chord]
  linarith only [he,mul_le_mul_of_nonneg_right h (sq_nonneg s)]

theorem step_le (m : ℕ) (hd : 0 ≤ d) (ht : 0 ≤ t) (hb : t ≤ 5*d) :
    ‖1-mfoldPolarPoint m d t‖ ≤ 6*d/m := by
  have hg : ‖1-polarUnit (d/m)‖ ≤ d/m := by
    apply le_of_sq_le_sq _ (div_nonneg hd (Nat.cast_nonneg _))
    rw [chord]
    linarith only [one_sub_cos_le_quad (d/m)]
  have hh : ‖(1:ℂ)-(rad m t:ℂ)‖ ≤ t/m := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Primitive.rad,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (div_nonneg ht (Nat.cast_nonneg _)))))]
    linarith only [Real.add_one_le_exp (-(t/m))]
  have he := dist_triangle (1:ℂ) (polarUnit (d/m)) (mfoldPolarPoint m d t)
  simp only [dist_eq_norm_sub] at he
  refine he.trans ?_
  rw [show polarUnit (d/m)-mfoldPolarPoint m d t =
      (1-(rad m t:ℂ))*polarUnit (d/m) by rw [sub_mul,one_mul];rfl,
    norm_mul,polarUnit_norm,mul_one]
  refine (add_le_add hg hh).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hb]) (Nat.cast_nonneg _)

end
end VortexM2.BoundaryLog
