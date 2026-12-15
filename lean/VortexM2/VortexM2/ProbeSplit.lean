import VortexM2.ProbeSpeedPoint

open Set MeasureTheory Filter
namespace VortexM2.Probe
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

def tax (c y s : ℝ) := 4*(c-Real.log (max y (s/width)))

theorem tax_cont (c : ℝ) (hy : 0 < y) : Continuous (tax c y) :=
  continuous_const.mul (continuous_const.sub
    ((continuous_const.max (continuous_id'.div_const width)).log
      (fun _ => (hy.trans_le (le_max_left _ _)).ne')))

theorem tax_pos (hc : CostOK t c) (hy : y ∈ Ioc 0 1) (hs : s ≤ width) :
    0 ≤ tax c y s := by
  have hl := Real.log_nonpos (hy.1.le.trans (le_max_left _ (s/width)))
    (max_le hy.2 ((div_le_one wp).mpr hs))
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr (hl.trans hc.2.1))

theorem tax_point (hc : CostOK t c) (hy : y ∈ Ioc 0 1) (hs : s ∈ Icc 0 width) :
    -kernelW Real.pi t s y ≤ tax c y s := by
  rw [tax,neg_le]
  rw [show -(4*(c-Real.log (max y (s/width)))) = 4*(Real.log (max y (s/width))-c) by ring]
  apply point hc hy (hy.1.trans_le (le_max_left _ _))
  rcases le_total y (s/width) with h|h
  · rw [max_eq_right h]
    exact (floor_N hs y).2
  rw [max_eq_left h]
  exact (floor_N hs y).1

theorem tax_int (c : ℝ) (hy : y ∈ Ioc 0 1) :
    (∫ s in (0:ℝ)..width, tax c y s) = 4*width*(c+1-y) := by
  have hp := mul_pos hy.1 wp
  have hq : y*width ≤ width := mul_le_of_le_one_left wp.le hy.2
  have hi := (tax_cont c hy.1).intervalIntegrable (μ := volume)
  have h₁ : (∫ s in (0:ℝ)..(y*width), tax c y s) =
      ∫ _ in (0:ℝ)..(y*width), 4*(c-Real.log y) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hp.le]
    intro s hs
    rw [tax,max_eq_left ((div_le_iff₀ wp).mpr hs.2)]
  have h₂ : (∫ s in (y*width)..width, tax c y s) =
      ∫ s in (y*width)..width, 4*((c+Real.log width)-Real.log s) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hq]
    intro s hs
    rw [tax,max_eq_right ((le_div_iff₀ wp).mpr hs.1),
      Real.log_div (hp.trans_le hs.1).ne' wp.ne']
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ (y*width)) (hi _ _),
    h₁,h₂,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      intervalIntegral.intervalIntegrable_log',integral_log,Real.log_mul hy.1.ne' wp.ne',
    intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
  ring

end
end VortexM2.Probe
