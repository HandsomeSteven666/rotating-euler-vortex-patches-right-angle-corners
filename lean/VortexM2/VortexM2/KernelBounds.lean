import VortexM2.Residual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set
namespace VortexM2

theorem kernelN_angular_minorant {s y : ℝ} (h : |s| ≤ Real.pi) :
    2 / Real.pi^2 * s^2 ≤ kernelN s y := by
  have hc := Real.cos_le_one_sub_mul_cos_sq h
  have hy := Real.one_le_cosh y
  unfold kernelN
  linarith

theorem exp_neg_mul_sinh_formula (y : ℝ) :
    Real.exp (-y) * Real.sinh y = (1-Real.exp (-2*y))/2 := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-y) * Real.exp y = 1 := by
    rw [← Real.exp_add]
    simp
  have h2 : Real.exp (-y) * Real.exp (-y) = Real.exp (-2*y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  linarith only [h1,h2,
    show Real.exp (-y) * ((Real.exp y-Real.exp (-y))/2) =
      (Real.exp (-y)*Real.exp y-Real.exp (-y)*Real.exp (-y))/2 by ring]

theorem exp_neg_mul_sinh_le (y : ℝ) : Real.exp (-y) * Real.sinh y ≤ y := by
  have h := Real.add_one_le_exp (-2*y)
  rw [exp_neg_mul_sinh_formula]
  linarith

/-- For the triangular source region, the weighted angular moment integrand
has at most an inverse angular singularity before the height integration. -/
theorem angular_integrand_conic_majorant {s y κ : ℝ} (hs : 0 < s)
    (hπ : s ≤ Real.pi) (hy : 0 ≤ y) (hys : y ≤ κ*s) :
    Real.exp (-y) * kernelU s y ≤ 1 + Real.pi^2*κ/(2*s) := by
  have hminor := kernelN_angular_minorant (y := y) (by rwa [abs_of_pos hs])
  have hbase : 0 < 2/Real.pi^2*s^2 := by positivity
  have he : Real.exp (-y) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hnum : 0 ≤ Real.exp (-y)*Real.sinh y :=
    mul_nonneg (Real.exp_pos _).le (Real.sinh_nonneg_iff.mpr hy)
  have h1 : Real.exp (-y)*Real.sinh y / kernelN s y ≤
      Real.exp (-y)*Real.sinh y / (2/Real.pi^2*s^2) :=
    div_le_div_of_nonneg_left hnum hbase hminor
  have h2 : Real.exp (-y)*Real.sinh y / (2/Real.pi^2*s^2) ≤
      κ*s / (2/Real.pi^2*s^2) :=
    div_le_div_of_nonneg_right ((exp_neg_mul_sinh_le y).trans hys) hbase.le
  have h3 : κ*s / (2/Real.pi^2*s^2) = Real.pi^2*κ/(2*s) := by
    field_simp [hs.ne', Real.pi_pos.ne']
    ring
  unfold kernelU
  rw [mul_add, mul_one, ← mul_div_assoc]
  exact add_le_add he (h1.trans (h2.trans_eq h3))

theorem angular_integrand_continuous_height {s : ℝ} (hs : 0 < s) (hπ : s ≤ Real.pi) :
    Continuous (fun y : ℝ => Real.exp (-y) * kernelU s y) := by
  have hN : Continuous (kernelN s) := Real.continuous_cosh.sub continuous_const
  have hne (y : ℝ) : kernelN s y ≠ 0 := by
    exact ne_of_gt ((show 0 < 2/Real.pi^2*s^2 by positivity).trans_le
      (kernelN_angular_minorant (y := y) (by rwa [abs_of_pos hs])))
  exact (Real.continuous_exp.comp continuous_neg).mul
    (continuous_const.add (Real.continuous_sinh.div hN hne))

theorem angular_inner_integrable {s b : ℝ} (hs : 0 < s) (hπ : s ≤ Real.pi) :
    IntervalIntegrable (fun y : ℝ => Real.exp (-y) * kernelU s y) MeasureTheory.volume 0 b :=
  (angular_integrand_continuous_height hs hπ).intervalIntegrable _ _

theorem angular_inner_bound {s b κ : ℝ} (hs : 0 < s) (hπ : s ≤ Real.pi)
    (hb : 0 ≤ b) (hκ : 0 ≤ κ) (hbs : b ≤ κ*s) :
    (∫ y in (0 : ℝ)..b, Real.exp (-y) * kernelU s y) ≤
      κ*s + Real.pi^2*κ^2/2 := by
  let C := 1 + Real.pi^2*κ/(2*s)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hI : IntervalIntegrable (fun _ : ℝ => C) MeasureTheory.volume 0 b :=
    continuous_const.intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on hb (angular_inner_integrable hs hπ) hI
    (fun y hy => angular_integrand_conic_majorant hs hπ hy.1 (hy.2.trans hbs))
  rw [intervalIntegral.integral_const] at h
  simp only [sub_zero, smul_eq_mul] at h
  have hm : b*C ≤ κ*s*C := mul_le_mul_of_nonneg_right hbs hC
  apply h.trans
  refine hm.trans_eq ?_
  dsimp [C]
  field_simp [hs.ne']
  ring

theorem angular_inner_nonneg {s b : ℝ} (hs : 0 < s) (hπ : s ≤ Real.pi) (hb : 0 ≤ b) :
    0 ≤ (∫ y in (0 : ℝ)..b, Real.exp (-y) * kernelU s y) := by
  apply intervalIntegral.integral_nonneg hb
  intro y hy
  have hpos : 0 < kernelN s y :=
    (show 0 < 2/Real.pi^2*s^2 by positivity).trans_le
      (kernelN_angular_minorant (y := y) (by rwa [abs_of_pos hs]))
  have hu : 0 ≤ kernelU s y := by
    unfold kernelU
    exact add_nonneg zero_le_one (div_nonneg (Real.sinh_nonneg_iff.mpr hy.1) hpos.le)
  exact mul_nonneg (Real.exp_pos _).le hu

theorem angular_outer_integrable {G : ℝ → ℝ} {κ : ℝ}
    (hG : Measurable G) (hκ : 0 ≤ κ)
    (h0 : ∀ s ∈ Ioc (0 : ℝ) Real.pi, 0 ≤ G s)
    (hcone : ∀ s ∈ Ioc (0 : ℝ) Real.pi, G s ≤ κ*s) :
    IntervalIntegrable
      (fun s => ∫ y in (0 : ℝ)..G s, Real.exp (-y) * kernelU s y)
      volume (0 : ℝ) Real.pi := by
  let J : ℝ × ℝ → ℝ := fun p =>
    {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ G p.1}.indicator
      (fun p => Real.exp (-p.2) * kernelU p.1 p.2) p
  have hs : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ G p.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hG.comp measurable_fst))
  have hN : Measurable (fun p : ℝ × ℝ => kernelN p.1 p.2) :=
    (Real.continuous_cosh.measurable.comp measurable_snd).sub
      (Real.continuous_cos.measurable.comp measurable_fst)
  have hu : Measurable (fun p : ℝ × ℝ => kernelU p.1 p.2) :=
    measurable_const.add ((Real.continuous_sinh.measurable.comp measurable_snd).div hN)
  have hJ : Measurable J :=
    ((Real.continuous_exp.measurable.comp measurable_snd.neg).mul hu).indicator hs
  have hInner : StronglyMeasurable (fun s : ℝ => ∫ y : ℝ, J (s,y)) :=
    hJ.stronglyMeasurable.integral_prod_right'
  have hEq : ∀ s ∈ Ioc (0 : ℝ) Real.pi,
      (∫ y : ℝ, J (s,y)) = (∫ y in (0 : ℝ)..G s, Real.exp (-y) * kernelU s y) := by
    intro s hs'
    rw [intervalIntegral.integral_of_le (h0 s hs'), ← integral_indicator measurableSet_Ioc]
    rfl
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
  let K := κ*Real.pi + Real.pi^2*κ^2/2
  have hK : IntegrableOn (fun _ : ℝ => K) (Ioc 0 Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp
      (continuous_const.intervalIntegrable _ _)
  have hAe := ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc (0 : ℝ) Real.pi) measurableSet_Ioc
  refine hK.mono' (hInner.aestronglyMeasurable.congr (hAe.mono hEq)) ?_
  filter_upwards [hAe] with s hs'
  rw [Real.norm_eq_abs, abs_of_nonneg (angular_inner_nonneg hs'.1 hs'.2 (h0 s hs'))]
  exact (angular_inner_bound hs'.1 hs'.2 (h0 s hs') hκ (hcone s hs')).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hs'.2 hκ) _)

theorem angular_inner_positive {s b : ℝ} (hs : 0 < s) (hπ : s ≤ Real.pi) (hb : 0 < b) :
    0 < (∫ y in (0 : ℝ)..b, Real.exp (-y) * kernelU s y) := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (angular_inner_integrable hs hπ) _ hb
  intro y hy
  have hpos : 0 < kernelN s y :=
    (show 0 < 2/Real.pi^2*s^2 by positivity).trans_le
      (kernelN_angular_minorant (y := y) (by rwa [abs_of_pos hs]))
  have hu : 0 < kernelU s y := by
    unfold kernelU
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (Real.sinh_nonneg_iff.mpr hy.1.le) hpos.le)
  exact mul_pos (Real.exp_pos _) hu

theorem angular_moment_positive {G : ℝ → ℝ} {κ : ℝ}
    (hG : Measurable G) (hκ : 0 ≤ κ)
    (hpos : ∀ s ∈ Ioc (0 : ℝ) Real.pi, 0 < G s)
    (hcone : ∀ s ∈ Ioc (0 : ℝ) Real.pi, G s ≤ κ*s) :
    0 < angularMoment G := by
  have hi := angular_outer_integrable hG hκ (fun s hs => (hpos s hs).le) hcone
  have hp : 0 < ∫ s in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..G s, Real.exp (-y) * kernelU s y := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on hi _ Real.pi_pos
    intro s hs
    exact angular_inner_positive hs.1 hs.2.le (hpos s ⟨hs.1, hs.2.le⟩)
  unfold angularMoment
  exact mul_pos (by positivity) hp

end VortexM2
#print axioms VortexM2.angular_integrand_conic_majorant

#print axioms VortexM2.angular_inner_bound

#print axioms VortexM2.angular_outer_integrable

#print axioms VortexM2.angular_moment_positive
