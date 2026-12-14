import VortexM2.WedgeDensity

open Set MeasureTheory Filter
namespace VortexM2.Wedge
open Vertical Band Source Sector
noncomputable section
variable {m : ℕ} {M d r x y t v a b k R : ℝ} {G : ℝ → ℝ}

def layerNet (m : ℕ) (G : ℝ → ℝ) (d t y : ℝ) :=
  weight m y * net (cutHeight G y) d t y

theorem u_section (r : ℝ) (hy : 0 < y) :
    2*(∫ s in r..Real.pi, kernelU s y) = width r + J r 0 y := by
  rw [zeroJ r hy, Vertical.width]
  change 2*(∫ s in r..Real.pi, 1+Reflected.mass y s) = _
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
    ((Reflected.mass_cont hy).intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem section_eq (m : ℕ) (G : ℝ → ℝ) (d : ℝ) (hy : 0 < y) (hne : t ≠ y) :
    horiz G (Source.test m d t t) y = layerNet m G d t y := by
  have hu := kernelU_angle_continuous hy
  have hw := kernelW_angle_continuous d t y hy hne
  let r := cutHeight G y
  have he (d : ℝ) : F r d |t-y| = F r d (t-y) := by
    rcases le_total 0 (t-y) with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,F,F]
    simp_rw [logs_even]
  have hi : (∫ s in r..Real.pi, kernelW d t s y) =
      width r*t+F r 0 y-F r d (t-y) := tail_eq r d hy hne
  change (∫ s in r..Real.pi, weight m y*kernelW d t s y -
    2*t*(weight m y*kernelU s y)) = weight m y*net r d t y
  rw [intervalIntegral.integral_sub ((hw.intervalIntegrable _ _).const_mul _)
    (((hu.intervalIntegrable _ _).const_mul _).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,hi,net,gainA,loss,he,he]
  linear_combination -weight m y*t*(u_section r hy)

theorem balance {Y : ℝ} (hd : d ∈ Ioc 0 Real.pi) (hg : Monotone G)
    (hc : Cap G Y k) (m : ℕ) (t : ℝ) :
    Integrable (layerNet m G d t) (heightMeasure Y) ∧
    (∫ y, layerNet m G d t y ∂heightMeasure Y) =
      4*Real.pi*(H m G d t-(t-height m t)*flux m G) := by
  have h := test_int m Y t t ⟨hd.1.le,hd.2⟩
  obtain ⟨hi,he⟩ := horizontal hg h
  have hq : horiz G (Source.test m d t t) =ᵐ[heightMeasure Y] layerNet m G d t := by
    have hn : ∀ᵐ y ∂heightMeasure Y, y ≠ t := ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [hn,ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioc 0 Y) measurableSet_Ioc] with y hy hy'
    exact section_eq m G d hy'.1 hy.symm
  refine ⟨hi.congr hq,?_⟩
  rw [← integral_congr_ae hq,← he,H,show potential m G d t-height m t*flux m G-
      (t-height m t)*flux m G = potential m G d t-t*flux m G by ring,
    real_test m hg.measurable hc ⟨hd.1.le,hd.2⟩,← mul_assoc,
    mul_one_div_cancel (by positivity : 4*Real.pi ≠ 0),one_mul]

def clip (x : ℝ) (f : ℝ → ℝ) := (Ioc 0 x).indicator f

theorem clip_ok {f : ℝ → ℝ} (hf : Continuous f) (hx : x ∈ Ioc 0 M) :
    Integrable (clip x f) (heightMeasure M) ∧
    (∫ y, clip x f y ∂heightMeasure M) = ∫ y in (0:ℝ)..x, f y := by
  have he := inter_eq_left.mpr (Ioc_subset_Ioc_right (a := (0:ℝ)) hx.2)
  unfold clip heightMeasure
  constructor
  · rw [integrable_indicator_iff measurableSet_Ioc,IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioc,he]
    exact (hf.intervalIntegrable 0 x).1
  rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,he,
    intervalIntegral.integral_of_le hx.1.le]
#print axioms balance

end
end VortexM2.Wedge
