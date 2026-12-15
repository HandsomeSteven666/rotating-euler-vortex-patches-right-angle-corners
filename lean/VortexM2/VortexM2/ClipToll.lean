import VortexM2.LogSingular
import VortexM2.ResidualContinuity

open Set MeasureTheory Filter
namespace VortexM2.Clip
noncomputable section
variable {d s y t x z a b r u v : ℝ} {F C : ℝ → ℝ} {m i j : ℕ}

def toll (d r : ℝ) : ℝ → ℝ :=
  (Ioc (d-r) (d+r)).indicator (fun s => 2*(Real.log r-Real.log (s-d)))

theorem toll_integrable (d r : ℝ) : Integrable (toll d r) volume := by
  have hc : IntervalIntegrable (fun _ => Real.log r) volume (d-r) (d+r) :=
    continuous_const.intervalIntegrable _ _
  exact (((hc.sub (log_shift_intervalIntegrable d _ _)).const_mul (2:ℝ)).1).integrable_indicator
    measurableSet_Ioc

theorem toll_eq (hr : 0 < r) (hne : s ≠ d) :
    toll d r s = 2*max 0 (Real.log r - Real.log (s-d)) := by
  have hp := abs_pos.mpr (sub_ne_zero.mpr hne)
  unfold toll
  by_cases h : s ∈ Ioc (d-r) (d+r)
  · have h' : |s-d| ≤ r := abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
    have hh := Real.log_le_log hp h'
    rw [Real.log_abs] at hh
    rw [indicator_of_mem h,max_eq_right (sub_nonneg.mpr hh)]
  have h' : r ≤ |s-d| := by
    by_contra! hh
    obtain ⟨h1,h2⟩ := abs_lt.mp hh
    exact h ⟨by linarith,by linarith⟩
  have hh := Real.log_le_log hr h'
  rw [Real.log_abs] at hh
  rw [indicator_of_not_mem h,max_eq_left (sub_nonpos.mpr hh),mul_zero]

theorem toll_mass (d r : ℝ) (hr : 0 < r) :
    ∫ s, toll d r s = 4*r := by
  have hc : IntervalIntegrable (fun _ => Real.log r) volume (d-r) (d+r) :=
    continuous_const.intervalIntegrable _ _
  rw [toll,integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : d-r ≤ d+r),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hc (log_shift_intervalIntegrable _ _ _),intervalIntegral.integral_const,
    smul_eq_mul,intervalIntegral.integral_comp_sub_right Real.log,integral_log,
    show d+r-d=r by ring,show d-r-d= -r by ring,Real.log_neg_eq_log]
  ring

end
end VortexM2.Clip
