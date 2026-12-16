import VortexM2.BoundaryLogDisc

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open Metric

theorem disc (hc : ‖c‖ ≤ 1) : DiffContOnCl ℂ (fun z => cap (c*z)) (ball (0:ℂ) 1) := by
  constructor
  · intro z hz
    rw [mem_ball,dist_zero_right] at hz
    have hl : 1-c*z ∈ Complex.slitPlane := by
      left
      rw [Complex.sub_re,Complex.one_re,sub_pos]
      have ht := (le_abs_self _).trans (Complex.abs_re_le_norm (c*z))
      rw [norm_mul] at ht
      exact ht.trans_lt ((mul_le_of_le_one_left (norm_nonneg _) hc).trans_lt hz)
    have hh : DifferentiableAt ℂ (fun x : ℂ => c*x) z := by fun_prop
    have hd : DifferentiableAt ℂ (fun x : ℂ => 1-c*x) z := differentiableAt_const _ |>.sub hh
    exact ((differentiableAt_const _ |>.sub (hh.pow 2)).mul
      ((Complex.differentiableAt_log hl).comp z hd)).differentiableWithinAt
  · intro z hz
    have hu := closure_ball_subset_closedBall hz
    rw [mem_closedBall,dist_zero_right] at hu
    have hl : ‖c*z‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hu
    exact ((cap_cont hl).comp (f:=fun z => c*z) (continuousAt_const.mul continuousAt_id)).continuousWithinAt

theorem unit_circle (s : ℝ) : circleMap 0 1 s = polarUnit s := by
  apply Complex.ext <;> simp [circleMap,polarUnit,Complex.exp_re,Complex.exp_im]

theorem avg (hc : ‖c‖ ≤ 1) :
    (∫ s in (0:ℝ)..2*Real.pi, cap (c * polarUnit s)) = 0 := by
  have hh := (disc hc).circleIntegral_sub_inv_smul (w:=0) (by simp)
  have hz : cap (c*0) = 0 := by simp [cap]
  rw [hz,smul_zero,circleIntegral] at hh
  simp only [deriv_circleMap,smul_eq_mul,sub_zero,unit_circle] at hh
  have he (s : ℝ) : polarUnit s * Complex.I * ((polarUnit s)⁻¹ * cap (c*polarUnit s)) =
      Complex.I * cap (c*polarUnit s) := by
    have hp : polarUnit s ≠ 0 := norm_ne_zero_iff.mp ((polarUnit_norm s).trans_ne one_ne_zero)
    field_simp
    ring
  simp_rw [he] at hh
  rw [intervalIntegral.integral_const_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left Complex.I_ne_zero

end
end VortexM2.BoundaryLog
