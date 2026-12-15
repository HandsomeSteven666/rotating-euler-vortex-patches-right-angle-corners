import VortexM2.AxisPole

open Set MeasureTheory Filter
namespace VortexM2.Axis
noncomputable section
open Sector
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

def angleLog (w : ℂ) := -2*Real.log ‖1-w‖

theorem log_step (hn : 0 < kernelN s y) :
    Real.log ‖step s y‖ = (Real.log 2 - y + Real.log (kernelN s y))/2 := by
  have h := congrArg Real.log (step_sq s y)
  rw [Real.log_pow,Real.log_mul (by positivity) hn.ne',Real.log_mul (by norm_num)
    (Real.exp_pos _).ne',Real.log_exp,Nat.cast_ofNat] at h
  linarith only [h]

theorem reflect (hn : 0 < kernelN s y) (hv : 0 < kernelN (s-d) (t-y)) :
    angleLog (step d t * pole s y) =
      t + Real.log (kernelN s y) - Real.log (kernelN (s-d) (t-y)) := by
  have he : 1-step d t*pole s y = (expPolar t d-expPolar y s)/step s y := by
    rw [pole,← div_eq_mul_inv,eq_div_iff (step_ne hn),sub_mul,one_mul,
      div_mul_cancel₀ _ (step_ne hn)]
    unfold step
    ring
  have hp : 0 < ‖expPolar t d-expPolar y s‖^2 := by rw [norm_sq_expPolar_sub]; positivity
  have ha : ‖expPolar t d-expPolar y s‖ ≠ 0 := by
    intro hx
    rw [hx] at hp
    norm_num at hp
  rw [angleLog,he,norm_div,Real.log_div ha (norm_ne_zero_iff.mpr (step_ne hn)),
    log_norm_expPolar_sub _ _ _ _ hv,log_step hn]
  ring

theorem pair (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s) (t y : ℝ) :
    kernelW d t s y =
      angleLog (step d t * pole s y) + angleLog (step (-d) t * pole s y) := by
  obtain ⟨ha,hb,hc⟩ := regular_cos_angles hd hs.1 hs.2.1 hs.2.2
  have hn : 0 < kernelN s y := sub_pos.mpr (ha.trans_le (Real.one_le_cosh _))
  have hm : 0 < kernelN (s-d) (t-y) := sub_pos.mpr (hb.trans_le (Real.one_le_cosh _))
  have hp : 0 < kernelN (s- -d) (t-y) := by
    rw [sub_neg_eq_add]
    exact sub_pos.mpr (hc.trans_le (Real.one_le_cosh _))
  rw [reflect hn hm,reflect hn hp,sub_neg_eq_add,kernelW,kernelN,kernelN,kernelN,
    kernelDminus,kernelDplus]
  ring

end
end VortexM2.Axis
