import VortexM2.NearDeltaWIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set MeasureTheory
namespace VortexM2

/-- Positive negative-log cutoff `λ(w) = max(-log |w|, 0)`. -/
noncomputable def logNegPos (w : ℝ) : ℝ := max (-Real.log |w|) 0

theorem logNegPos_nonneg (w : ℝ) : 0 ≤ logNegPos w := le_max_right _ _

theorem logNegPos_eq_zero_of_one_le {w : ℝ} (hw : 1 ≤ |w|) : logNegPos w = 0 := by
  unfold logNegPos
  apply max_eq_right
  have : 0 ≤ Real.log |w| := Real.log_nonneg hw
  linarith

theorem logNegPos_eq_neg_log_of_Ioo {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) :
    logNegPos w = -Real.log w := by
  unfold logNegPos
  rw [abs_of_pos hw0]
  apply max_eq_left
  have : Real.log w ≤ 0 := Real.log_nonpos hw0.le hw1
  linarith

/-- Exact primitive `∫_a^b u * log u du = [u²/2 log u - u²/4]_a^b` for `0 < a`, `0 < b`. -/
theorem integral_mul_log_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ u in a..b, u * Real.log u) =
      (b ^ 2 / 2 * Real.log b - b ^ 2 / 4) - (a ^ 2 / 2 * Real.log a - a ^ 2 / 4) := by
  have hcont : ContinuousOn (fun u : ℝ => u * Real.log u) (uIcc a b) := by
    intro u hu
    have hpos : 0 < u := lt_of_lt_of_le (lt_min ha hb) hu.1
    exact (continuousAt_id.mul (Real.continuousAt_log hpos.ne')).continuousWithinAt
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hcont.intervalIntegrable
  intro u hu
  have hpos : 0 < u := lt_of_lt_of_le (lt_min ha hb) hu.1
  have d1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) u u := by
    convert (hasDerivAt_pow 2 u).div_const (2 : ℝ) using 1; ring
  have d2 : HasDerivAt (fun t : ℝ => t ^ 2 / 4) (u / 2) u := by
    convert (hasDerivAt_pow 2 u).div_const (4 : ℝ) using 1; ring
  convert (d1.mul (Real.hasDerivAt_log hpos.ne')).sub d2 using 1
  field_simp [hpos.ne']
  ring

/-- Exact primitive `∫_a^b u² * log u du = [u³/3 log u - u³/9]_a^b` for `0 < a`, `0 < b`. -/
theorem integral_sq_mul_log_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ u in a..b, u ^ 2 * Real.log u) =
      (b ^ 3 / 3 * Real.log b - b ^ 3 / 9) - (a ^ 3 / 3 * Real.log a - a ^ 3 / 9) := by
  have hcont : ContinuousOn (fun u : ℝ => u ^ 2 * Real.log u) (uIcc a b) := by
    intro u hu
    have hpos : 0 < u := lt_of_lt_of_le (lt_min ha hb) hu.1
    exact (((continuous_pow 2).continuousAt).mul (Real.continuousAt_log hpos.ne')).continuousWithinAt
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hcont.intervalIntegrable
  intro u hu
  have hpos : 0 < u := lt_of_lt_of_le (lt_min ha hb) hu.1
  have d1 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (u ^ 2) u := by
    convert (hasDerivAt_pow 3 u).div_const (3 : ℝ) using 1; ring
  have d2 : HasDerivAt (fun t : ℝ => t ^ 3 / 9) (u ^ 2 / 3) u := by
    convert (hasDerivAt_pow 3 u).div_const (9 : ℝ) using 1; ring
  convert (d1.mul (Real.hasDerivAt_log hpos.ne')).sub d2 using 1
  field_simp [hpos.ne']
  ring

private theorem mul_abs_log_le_half {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    u * |Real.log u| ≤ 1 / 2 := by
  rw [abs_of_nonpos (Real.log_nonpos hu0.le hu1)]
  have hsq : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
  have h1 := Real.log_le_sub_one_of_pos (div_pos zero_lt_one hsq)
  have h2 : Real.log (1 / Real.sqrt u) = -Real.log u / 2 := by
    rw [one_div, Real.log_inv, Real.log_sqrt hu0.le]; ring
  have hlog : -Real.log u ≤ 2 * (1 / Real.sqrt u) - 2 := by linarith
  have hmul : u * (-Real.log u) ≤ u * (2 * (1 / Real.sqrt u) - 2) :=
    mul_le_mul_of_nonneg_left hlog hu0.le
  have hsq2 : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu0.le
  have heq : u * (2 * (1 / Real.sqrt u) - 2) = 2 * Real.sqrt u - 2 * u := by
    field_simp [hsq.ne']
    nlinarith [hsq2]
  rw [heq] at hmul
  have hquad : 2 * Real.sqrt u - 2 * u ≤ 1 / 2 := by
    have := sq_nonneg (2 * Real.sqrt u - 1)
    nlinarith
  exact hmul.trans hquad

/-- Lemma `lem:log-moments` (1): `4 * ∫_0^4 u |log u| du ≤ 32 * log 4 - 13`. -/
theorem log_moment_u_abs_log_bound :
    4 * (∫ u in (0 : ℝ)..4, u * |Real.log u|) ≤ 32 * Real.log 4 - 13 := by
  have hi1 : IntervalIntegrable (fun u : ℝ => u * |Real.log u|) volume 0 1 := by
    have hlog : IntervalIntegrable (fun u : ℝ => |Real.log u|) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 1)).abs
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hlog ⊢
    refine hlog.mono' (continuous_id.aestronglyMeasurable.mul
      (continuous_abs.measurable.comp Real.measurable_log).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hu.1, abs_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) hu.2
  have hi2 : IntervalIntegrable (fun u : ℝ => u * |Real.log u|) volume 1 4 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    intro u hu
    have hpos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
    exact (continuousAt_id.mul (Real.continuousAt_log hpos.ne').abs).continuousWithinAt
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hpart1 : (∫ u in (0 : ℝ)..1, u * |Real.log u|) ≤ 1 / 2 := by
    have hle : (∫ u in (0 : ℝ)..1, u * |Real.log u|) ≤ ∫ _ in (0 : ℝ)..1, (1 / 2 : ℝ) := by
      simp_rw [intervalIntegral.integral_of_le zero_le_one]
      apply integral_mono_ae hi1.1 (integrable_const _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact mul_abs_log_le_half hu.1 hu.2
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
    linarith
  have hpart2 : (∫ u in (1 : ℝ)..4, u * |Real.log u|) = 8 * Real.log 4 - 15 / 4 := by
    have hcongr : EqOn (fun u : ℝ => u * |Real.log u|) (fun u => u * Real.log u) (uIcc 1 4) := by
      intro u hu
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 4)] at hu
      dsimp only
      rw [abs_of_nonneg (Real.log_nonneg hu.1)]
    rw [intervalIntegral.integral_congr hcongr, integral_mul_log_pos (by norm_num) (by norm_num)]
    simp only [Real.log_one]
    ring
  rw [hpart2]
  linarith

/-- Lemma `lem:log-moments` (2): `4 * ∫_0^4 u² |log u| du ≤ (256 / 3) * log 4 - 243 / 9`. -/
theorem log_moment_u2_abs_log_bound :
    4 * (∫ u in (0 : ℝ)..4, u ^ 2 * |Real.log u|) ≤ 256 / 3 * Real.log 4 - 243 / 9 := by
  have hi1 : IntervalIntegrable (fun u : ℝ => u ^ 2 * |Real.log u|) volume 0 1 := by
    have hlog : IntervalIntegrable (fun u : ℝ => |Real.log u|) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 1)).abs
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hlog ⊢
    refine hlog.mono' ((continuous_pow 2).aestronglyMeasurable.mul
      (continuous_abs.measurable.comp Real.measurable_log).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg u), abs_abs]
    have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    exact mul_le_of_le_one_left (abs_nonneg _) hu2
  have hi2 : IntervalIntegrable (fun u : ℝ => u ^ 2 * |Real.log u|) volume 1 4 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    intro u hu
    have hpos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
    exact (((continuous_pow 2).continuousAt).mul (Real.continuousAt_log hpos.ne').abs).continuousWithinAt
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hpart1 : (∫ u in (0 : ℝ)..1, u ^ 2 * |Real.log u|) ≤ 1 / 4 := by
    have hle : (∫ u in (0 : ℝ)..1, u ^ 2 * |Real.log u|) ≤ ∫ u in (0 : ℝ)..1, (u / 2) := by
      simp_rw [intervalIntegral.integral_of_le zero_le_one]
      apply integral_mono_ae hi1.1 ((continuous_id.div_const 2).intervalIntegrable _ _).1
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have h1 := mul_le_mul_of_nonneg_left (mul_abs_log_le_half hu.1 hu.2) hu.1.le
      simp only [id]
      nlinarith
    have hint : (∫ u in (0 : ℝ)..1, (u / 2)) = 1 / 4 := by
      rw [intervalIntegral.integral_div, integral_id]; norm_num
    linarith
  have hpart2 : (∫ u in (1 : ℝ)..4, u ^ 2 * |Real.log u|) = 64 / 3 * Real.log 4 - 63 / 9 := by
    have hcongr : EqOn (fun u : ℝ => u ^ 2 * |Real.log u|) (fun u => u ^ 2 * Real.log u) (uIcc 1 4) := by
      intro u hu
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 4)] at hu
      dsimp only
      rw [abs_of_nonneg (Real.log_nonneg hu.1)]
    rw [intervalIntegral.integral_congr hcongr, integral_sq_mul_log_pos (by norm_num) (by norm_num)]
    simp only [Real.log_one]
    ring
  rw [hpart2]
  linarith

/-- Core unit integral: `∫_0^1 logNegPos w dw = 1`. -/
theorem integral_logNegPos_unit : (∫ w in (0 : ℝ)..1, logNegPos w) = 1 := by
  have hcongr : ∀ w ∈ uIoc (0 : ℝ) 1, logNegPos w = -Real.log w := by
    intro w hw
    rw [uIoc_of_le zero_le_one] at hw
    exact logNegPos_eq_neg_log_of_Ioo hw.1 hw.2
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hcongr),
    intervalIntegral.integral_neg, integral_log]
  norm_num

/-- Wide-cone Step 2 scalar assembly:
`26 * 8 + (32 * log 4 - 13) + 8 + 8 ≤ 260`,
`26 * (64/3) + (256/3 * log 4 - 246/9) + 16 + 32 ≤ 700`,
and `700 + 192 ≤ 1180`, giving `260 / 4 = 65` and `1180 / 4 = 295`,
and `29 + 116 + 20 + 65 + 295 = 525`. -/
theorem near_density_wide_scalar_caps :
    26 * 8 + (32 * Real.log 4 - 13) + 8 + 8 ≤ 260 ∧
    26 * (64 / 3 : ℝ) + (256 / 3 * Real.log 4 - 243 / 9) + 16 + 32 ≤ 700 ∧
    (700 : ℝ) + 192 ≤ 1180 ∧
    (29 : ℝ) + 116 + 20 + 65 + 295 = 525 := by
  have hlog4 : Real.log 4 ≤ 139 / 100 := by
    -- 4 ≤ exp(139/100) since (1 + 139/400)^4 ≤ exp(139/100) and (539/400)^4 = 3.29... wait, use (1 + 139/1600)^16!
    -- Even simpler: exp(139/100) ≥ 1 + x + x^2/2 + x^3/6 + x^4/24 for x = 139/100:
    -- 1 + 1.39 + 0.96605 + 0.44760 + 0.15554 + 0.04324 = 4.00243 > 4!!
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hs := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 139 / 100 by norm_num) 6
    have hnum : (4 : ℝ) ≤ ∑ i ∈ Finset.range 6, (139 / 100 : ℝ) ^ i / i.factorial := by
      norm_num [Finset.sum_range_succ, Nat.factorial_succ]
    exact hnum.trans hs
  refine ⟨by linarith, by linarith, by norm_num, by norm_num⟩

#print axioms integral_mul_log_pos
#print axioms integral_sq_mul_log_pos
#print axioms log_moment_u_abs_log_bound
#print axioms log_moment_u2_abs_log_bound
#print axioms integral_logNegPos_unit
#print axioms near_density_wide_scalar_caps
end VortexM2
