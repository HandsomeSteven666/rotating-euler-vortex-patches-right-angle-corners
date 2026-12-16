import VortexM2.BoundaryLogPhysical

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped Topology
open Metric

def cap (z : ℂ) := (1-z^2)*Complex.log (1-z)
def xt (z : ℂ) := z*Complex.log z

theorem xt_zero : ContinuousAt xt 0 := by
  rw [ContinuousAt,show xt 0 = 0 by simp [xt],tendsto_zero_iff_norm_tendsto_zero]
  let h : ℂ → ℝ := fun z => |‖z‖ * Real.log ‖z‖| + ‖z‖*Real.pi
  have hc : Continuous h :=
    (Real.continuous_mul_log.comp continuous_norm).abs.add (continuous_norm.mul continuous_const)
  have ht : Tendsto h (𝓝 0) (𝓝 0) := by
    simpa only [show h 0 = 0 by simp [h]] using hc.tendsto 0
  refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) ht
  have h₀ := Complex.norm_le_abs_re_add_abs_im (Complex.log z)
  rw [Complex.log_re,Complex.log_im] at h₀
  have hh := h₀.trans (add_le_add le_rfl (Complex.abs_arg_le_pi z))
  rw [xt,norm_mul]
  refine (mul_le_mul_of_nonneg_left hh (norm_nonneg z)).trans ?_
  unfold h
  rw [mul_add,abs_mul,abs_norm]

theorem cap_cont {z : ℂ} (hz : ‖z‖ ≤ 1) : ContinuousAt cap z := by
  by_cases he : z = 1
  · subst z
    have ht : ContinuousAt xt (1-(1:ℂ)) := by rw [sub_self];exact xt_zero
    have hx : cap = fun z : ℂ => (1+z)*xt (1-z) := by
      funext w
      unfold cap xt
      ring
    rw [hx]
    exact (continuousAt_const.add continuousAt_id).mul
      (ht.comp (f:=fun z : ℂ => 1-z) (continuousAt_const.sub continuousAt_id))
  have hm : 1-z ∈ Complex.slitPlane := by
    by_cases hi : (1-z).im = 0
    · left
      have h₀ := (le_abs_self z.re).trans ((Complex.abs_re_le_norm z).trans hz)
      rw [Complex.sub_re,Complex.one_re,sub_pos]
      exact lt_of_le_of_ne h₀ (fun h => he (Complex.ext h (by simpa using hi)))
    exact Or.inr hi
  exact (continuousAt_const.sub (continuousAt_id.pow 2)).mul
    ((Complex.differentiableAt_log hm).continuousAt.comp
      (f:=fun z : ℂ => 1-z) (continuousAt_const.sub continuousAt_id))

end
end VortexM2.BoundaryLog
