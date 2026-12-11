import VortexM2.ResidualAngle
import Mathlib.Analysis.SpecialFunctions.Integrals

open MeasureTheory Set Filter
namespace VortexM2

theorem log_kernelN_abs_bound {x y M : ℝ} (hx : x ≠ 0) (hπ : |x| ≤ Real.pi)
    (hM : 0 ≤ M) (hy : |y| ≤ M) :
    |Real.log (kernelN x y)| ≤
      Real.log (Real.cosh M + 1) + |Real.log (2/Real.pi^2)| + 2*|Real.log x| := by
  let c : ℝ := 2/Real.pi^2
  have hc : 0 < c := by dsimp [c]; positivity
  have hminor : c*x^2 ≤ kernelN x y := kernelN_angular_minorant hπ
  have hpos : 0 < c*x^2 := mul_pos hc (sq_pos_of_ne_zero hx)
  have hupper : kernelN x y ≤ Real.cosh M + 1 := by
    have h := Real.cosh_le_cosh.mpr (abs_of_nonneg hM ▸ hy)
    have hco := Real.neg_one_le_cos x
    unfold kernelN
    linarith
  have hu := Real.log_le_log (hpos.trans_le hminor) hupper
  have hl := Real.log_le_log hpos hminor
  rw [Real.log_mul hc.ne' (pow_ne_zero _ hx), Real.log_pow] at hl
  have hU : 0 ≤ Real.log (Real.cosh M+1) := Real.log_nonneg (by linarith [Real.one_le_cosh M])
  change |Real.log (kernelN x y)| ≤ Real.log (Real.cosh M+1) + |Real.log c| + 2*|Real.log x|
  rw [abs_le]
  constructor
  · norm_num at hl
    linarith [neg_abs_le (Real.log c), neg_abs_le (Real.log x)]
  · linarith [abs_nonneg (Real.log c), abs_nonneg (Real.log x)]

theorem log_shift_intervalIntegrable (d a b : ℝ) :
    IntervalIntegrable (fun s => Real.log (s-d)) volume a b := by
  have hi : IntervalIntegrable Real.log volume (a-d) (b-d) := intervalIntegral.intervalIntegrable_log'
  simpa using hi.comp_sub_right d

theorem log_kernelN_shift_variable_integrable {g : ℝ → ℝ} {d a b M : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M) (hg : Measurable g)
    (harg : ∀ s ∈ Ioc a b, |s-d| ≤ Real.pi)
    (hcap : ∀ s ∈ Ioc a b, |g s| ≤ M) :
    IntervalIntegrable (fun s => Real.log (kernelN (s-d) (g s))) volume a b := by
  let C : ℝ := Real.log (Real.cosh M + 1) + |Real.log (2/Real.pi^2)|
  have hi : IntervalIntegrable (fun s => C+2*|Real.log (s-d)|) volume a b :=
    (continuous_const.intervalIntegrable _ _).add
      ((log_shift_intervalIntegrable d a b).abs.const_mul 2)
  have hm : Measurable (fun s => Real.log (kernelN (s-d) (g s))) :=
    Real.measurable_log.comp
      ((Real.continuous_cosh.measurable.comp hg).sub
        (Real.continuous_cos.measurable.comp (measurable_id.sub measurable_const)))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hi ⊢
  refine hi.mono' hm.aestronglyMeasurable ?_
  have hmem := ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc a b) measurableSet_Ioc
  have hne : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioc a b)), s ≠ d :=
    ae_restrict_of_ae (by
      rw [ae_iff]
      simpa only [not_ne_iff, setOf_eq_eq_singleton] using measure_singleton d)
  filter_upwards [hmem, hne] with s hs hsd
  rw [Real.norm_eq_abs]
  exact log_kernelN_abs_bound (sub_ne_zero.mpr hsd) (harg s hs) hM (hcap s hs)

theorem kernelN_shift_rectangle_integrable {g : ℝ × ℝ → ℝ}
    {d a b M Y : ℝ} (hab : a ≤ b) (hM : 0 ≤ M) (hg : Measurable g)
    (harg : ∀ s ∈ Ioc a b, |s-d| ≤ Real.pi)
    (hcap : ∀ s ∈ Ioc a b, ∀ y ∈ Ioc (0:ℝ) Y, |g (s,y)| ≤ M) :
    Integrable (fun p : ℝ × ℝ => Real.log (kernelN (p.1-d) (g p)))
      (((volume : Measure ℝ).restrict (Ioc a b)).prod ((volume : Measure ℝ).restrict (Ioc 0 Y))) := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let ν := (volume : Measure ℝ).restrict (Ioc 0 Y)
  let C : ℝ := Real.log (Real.cosh M + 1) + |Real.log (2/Real.pi^2)|
  let B := fun s : ℝ => C+2*|Real.log (s-d)|
  have hi : IntervalIntegrable B volume a b :=
    (continuous_const.intervalIntegrable _ _).add
      ((log_shift_intervalIntegrable d a b).abs.const_mul 2)
  have hB : Integrable B μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hi
  have hB2 : Integrable (fun p : ℝ × ℝ => B p.1) (μ.prod ν) := by
    simpa only [mul_one] using hB.mul_prod
      (integrable_const (μ := ν) (1:ℝ))
  have hm : Measurable (fun p : ℝ × ℝ => Real.log (kernelN (p.1-d) (g p))) :=
    Real.measurable_log.comp
      ((Real.continuous_cosh.measurable.comp hg).sub
        (Real.continuous_cos.measurable.comp (measurable_fst.sub measurable_const)))
  refine hB2.mono' hm.aestronglyMeasurable ?_
  have hmem := ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc a b) measurableSet_Ioc
  have hmemY := ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc (0:ℝ) Y) measurableSet_Ioc
  have hne : ∀ᵐ s ∂μ, s ≠ d := ae_restrict_of_ae (by
      rw [ae_iff]
      simpa only [not_ne_iff, setOf_eq_eq_singleton] using measure_singleton d)
  have hmeasB : Measurable (fun p : ℝ × ℝ => B p.1) := by
    have hlog : Measurable (fun p : ℝ × ℝ => Real.log (p.1-d)) :=
      Real.measurable_log.comp (measurable_fst.sub measurable_const)
    simpa only [B, Real.norm_eq_abs] using
      (measurable_const.add (measurable_const.mul hlog.norm) :
        Measurable (fun p : ℝ × ℝ => C + 2 * ‖Real.log (p.1-d)‖))
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_le hm.norm hmeasB)).mpr ?_
  filter_upwards [hmem, hne] with s hs hsd
  filter_upwards [hmemY] with y hy
  rw [Real.norm_eq_abs]
  exact log_kernelN_abs_bound (sub_ne_zero.mpr hsd) (harg s hs) hM (hcap s hs y hy)

end VortexM2
#print axioms VortexM2.log_kernelN_shift_variable_integrable

#print axioms VortexM2.kernelN_shift_rectangle_integrable
