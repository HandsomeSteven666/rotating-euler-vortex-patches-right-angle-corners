import VortexM2.RegularizedPatchDerivative
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Set MeasureTheory Filter Topology
namespace VortexM2
set_option maxHeartbeats 700000

noncomputable def streamSmoothingScale (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem streamSmoothingScale_pos (n : ℕ) : 0 < streamSmoothingScale n := by
  unfold streamSmoothingScale
  positivity

theorem streamSmoothingScale_le_one (n : ℕ) : streamSmoothingScale n ≤ 1 := by
  unfold streamSmoothingScale
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem streamSmoothingScale_tendsto :
    Tendsto streamSmoothingScale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem regularizedLog_tendsto_log_norm {w : ℂ} (hw : w ≠ 0) :
    Tendsto (fun n => regularizedLog (streamSmoothingScale n) w) atTop (𝓝 (Real.log ‖w‖)) := by
  have hr : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hpow : Tendsto (fun n => ‖w‖^2+streamSmoothingScale n^2) atTop (𝓝 (‖w‖^2)) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero] using
      (tendsto_const_nhds.add (streamSmoothingScale_tendsto.pow 2))
  have hlog := (Real.continuousAt_log (pow_ne_zero 2 hr.ne')).tendsto.comp hpow
  have h := hlog.const_mul (1/2 : ℝ)
  convert h using 1
  rw [Real.log_pow]
  ring

theorem regularizedLog_dominated {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) {w : ℂ} (hw : w ≠ 0) :
    ‖regularizedLog ε w‖ ≤ ‖Real.log ‖w‖‖ + ‖regularizedLog 1 w‖ := by
  have hr : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hsq : 0 < ‖w‖^2 := pow_pos hr 2
  have h₁ : Real.log ‖w‖ ≤ regularizedLog ε w := by
    have h := Real.log_le_log hsq (le_add_of_nonneg_right (sq_nonneg ε))
    rw [Real.log_pow] at h
    norm_num at h
    unfold regularizedLog
    linarith
  have h₂ : regularizedLog ε w ≤ regularizedLog 1 w := by
    unfold regularizedLog
    refine mul_le_mul_of_nonneg_left (Real.log_le_log
      (add_pos_of_pos_of_nonneg hsq (sq_nonneg _)) ?_) (by norm_num)
    nlinarith [sq_nonneg (1-ε)]
  simp only [Real.norm_eq_abs]
  rw [abs_le]
  constructor
  · linarith [le_abs_self (-Real.log ‖w‖), abs_neg (Real.log ‖w‖), abs_nonneg (regularizedLog 1 w)]
  · linarith [le_abs_self (regularizedLog 1 w), abs_nonneg (Real.log ‖w‖)]

theorem regularizedPatchLog_tendsto {D : Set ℂ} (hD : MeasurableSet D)
    (hB : Bornology.IsBounded D) (z : ℂ) :
    Tendsto (fun n => ∫ y in D, regularizedLog (streamSmoothingScale n) (z-y)) atTop
      (𝓝 (∫ y in D, Real.log ‖z-y‖)) := by
  have hne : ∀ᵐ y : ℂ ∂(volume : Measure ℂ), z-y ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq,not_not,sub_eq_zero]
    have hS : {y : ℂ | z = y} = {z} := by ext y; simp [eq_comm]
    simp [hS]
  have hneD := ae_restrict_of_ae (s := D) hne
  apply tendsto_integral_of_dominated_convergence
    (bound := fun y => ‖Real.log ‖z-y‖‖+‖regularizedLog 1 (z-y)‖)
  · intro n
    exact ((regularizedLog_continuous (streamSmoothingScale_pos n)).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact (log_norm_integrableOn_of_bounded hD hB z).norm.add
      (regularizedLog_integrableOn_of_bounded hB zero_lt_one z).norm
  · intro n
    exact hneD.mono (fun y hy => regularizedLog_dominated
      (streamSmoothingScale_pos n) (streamSmoothingScale_le_one n) hy)
  · exact hneD.mono (fun y hy => regularizedLog_tendsto_log_norm hy)

theorem patchLog_hasFDerivAt {D : Set ℂ} (hD : MeasurableSet D)
    (hB : Bornology.IsBounded D) (z : ℂ) :
    HasFDerivAt (fun x : ℂ => ∫ y in D, Real.log ‖x-y‖)
      (∫ y in D, logDerivative (z-y)) z := by
  let f' := fun n (x : ℂ) => ∫ y in D, regularizedLogDerivative (streamSmoothingScale n) (x-y)
  let g' := fun x : ℂ => ∫ y in D, logDerivative (x-y)
  have hU : TendstoUniformly f' g' atTop := by
    apply Metric.tendstoUniformly_iff.2
    intro ε hε
    have hf : Tendsto (fun n => Real.pi^2*streamSmoothingScale n) atTop (𝓝 0) := by
      simpa only [mul_zero] using streamSmoothingScale_tendsto.const_mul (Real.pi^2)
    filter_upwards [(tendsto_order.1 hf).2 ε hε] with n hn x
    rw [dist_comm, dist_eq_norm]
    exact (regularizedPatchGradient_error hD hB (streamSmoothingScale_pos n) x).trans_lt hn
  exact hasFDerivAt_of_tendstoUniformly hU
    (fun n x => regularizedPatchLog_hasFDerivAt hB (streamSmoothingScale_pos n) x)
    (regularizedPatchLog_tendsto hD hB) z

#print axioms patchLog_hasFDerivAt
end VortexM2
