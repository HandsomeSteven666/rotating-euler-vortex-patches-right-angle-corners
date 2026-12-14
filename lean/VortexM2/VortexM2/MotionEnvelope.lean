import VortexM2.MotionTube

open Set MeasureTheory Filter
namespace VortexM2.Motion
open Sector Low
noncomputable section
variable {m : ℕ} {r s d t y u z a b M : ℝ} {G H : ℝ → ℝ} {c : List ℚ} {x : E}

theorem abs_int : absoluteLogEnvelope ≤ 43 := by
  let R := 3*Real.pi
  let f := fun x : ℝ => |Real.log x|
  have hp : 1 ≤ R := by unfold R; linarith [Real.pi_gt_three]
  have h0 : 0 < R := by linarith
  have hf (a b : ℝ) : IntervalIntegrable f volume a b := intervalIntegral.intervalIntegrable_log'.abs
  have h1 : (∫ x in (0:ℝ)..1, f x) = 1 := by
    have he : (∫ x in (0:ℝ)..1, f x) = ∫ x in (0:ℝ)..1, -Real.log x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      exact abs_of_nonpos (Real.log_nonpos hx.1 hx.2)
    rw [he,intervalIntegral.integral_neg,integral_log]; norm_num
  have h2 : (∫ x in (1:ℝ)..R, f x) = R*Real.log R-R+1 := by
    have he : (∫ x in (1:ℝ)..R, f x) = ∫ x in (1:ℝ)..R, Real.log x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hp] at hx
      exact abs_of_nonneg (Real.log_nonneg hx.1)
    rw [he,integral_log]; simp
  have hm : (∫ x in (-R)..0, f x) = ∫ x in (0:ℝ)..R, f x := by
    have h := intervalIntegral.integral_comp_sub_left (a := -R) (b := 0) f 0
    simpa [f] using h
  have hlog : Real.log R ≤ 3 := by
    have hh := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 3 by norm_num) 5
    norm_num [Finset.sum_range_succ,Nat.factorial] at hh
    apply (Real.log_le_iff_le_exp h0).mpr
    unfold R; linarith [Real.pi_lt_d2]
  have hb : R ≤ 19/2 := by unfold R; linarith [Real.pi_lt_d2]
  unfold absoluteLogEnvelope
  rw [neg_mul]
  change (∫ x in (-R)..R, f x) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf (-R) 0) (hf 0 R),hm,
    ← intervalIntegral.integral_add_adjacent_intervals (hf 0 1) (hf 1 R),h1,h2]
  linarith only [hb,mul_le_mul_of_nonneg_left hlog h0.le]

theorem cap_log : radialLogCap (2*(16/5)) ≤ 10 := by
  have h : Real.log (Real.cosh (2*(16/5))+1) ≤ 8 := by
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    rw [Real.cosh_eq,show (8:ℝ) = 7+1 by norm_num,Real.exp_add]
    linarith only [Real.exp_le_exp.mpr (by norm_num : 2*(16/5:ℝ) ≤ 7),
      Real.exp_le_one_iff.mpr (by norm_num : -(2*(16/5):ℝ) ≤ 0),
      Real.add_one_le_exp 7,mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos 7).le]
  have hv : 0 < Real.pi^2/2 := by positivity
  have hu : 1 ≤ Real.pi^2/2 := by nlinarith [Real.pi_gt_three]
  have hh : Real.log (Real.pi^2/2) ≤ 2 := by
    apply (Real.log_le_iff_le_exp hv).mpr
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    have h' := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1 by norm_num) 4
    norm_num [Finset.sum_range_succ,Nat.factorial] at h'
    nlinarith [Real.pi_lt_d2,Real.pi_pos]
  rw [radialLogCap,show 2/Real.pi^2 = (Real.pi^2/2)⁻¹ by rw [inv_div],
    Real.log_inv,abs_neg,abs_of_nonneg (Real.log_nonneg hu)]
  linarith

def env (d : ℝ) := kernelWEnvelope d (16/5) (16/5)

theorem env_int (hd : d ∈ Ioc 0 Real.pi) :
    Integrable (env d) μ ∧ (∫ s, env d s ∂μ) ≤ 600 := by
  refine ⟨(kernelWEnvelope_intervalIntegrable _ _ _).1,?_⟩
  rw [μ,← intervalIntegral.integral_of_le Real.pi_pos.le]
  refine (kernelWEnvelope_integral_uniform ⟨hd.1.le,hd.2⟩ (by norm_num) le_rfl).trans ?_
  unfold uniformWEnvelope
  linarith only [abs_int, Real.pi_lt_d2,mul_le_mul_of_nonneg_left cap_log Real.pi_pos.le]

end
end VortexM2.Motion
