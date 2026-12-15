import VortexM2.AxisCoarsePoint

open Set MeasureTheory Filter
namespace VortexM2.Axis
noncomputable section
open Sector
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

variable {P : ℝ → ℝ}

theorem mixed_bound (hm : 2 ≤ m) (hf : Ridge.Data F) (hp : SmallRatio P) :
    Integrable (Margin.mixed m F P) phaseMeasure ∧
    (∫ s, |Margin.mixed m F P s| ∂phaseMeasure) ≤ 24*10^13 := by
  let f := fun p : ℝ × ℝ => Margin.integralTerm m F P p.1 p.2
  have hmeas : Measurable f := by
    have hg := hf.meas
    have hP := hp.meas
    unfold f Margin.integralTerm Margin.w Margin.W Margin.value height weight kernelW
      kernelDminus kernelDplus kernelU kernelN
    fun_prop
  let g := fun p : ℝ × ℝ => |coarse p| + |coarse p.swap|
  have hg : Integrable g (phaseMeasure.prod phaseMeasure) := coarse_int.abs.add coarse_int.swap.abs
  have hpt : ∀ᵐ p ∂phaseMeasure.prod phaseMeasure, |f p| ≤ g p := by
    simp_rw [← Real.norm_eq_abs (f _)]
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hmeas.norm
      (show Measurable g by
        unfold g coarse Motion.env kernelWEnvelope
        fun_prop))).mpr
    filter_upwards [regular_ae 0] with s hs
    filter_upwards [regular_ae s] with t ht
    rw [Real.norm_eq_abs]
    exact pair_point hm hf hp hs.1 ht
  have hi : Integrable f (phaseMeasure.prod phaseMeasure) := by
    refine hg.mono' hmeas.aestronglyMeasurable ?_
    exact hpt.mono fun p hx => by rw [Real.norm_eq_abs]; exact hx
  refine ⟨hi.integral_prod_left,?_⟩
  have he (s : ℝ) : |Margin.mixed m F P s| ≤ ∫ t, |f (s,t)| ∂phaseMeasure := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=phaseMeasure) (fun t => f (s,t))
  refine (integral_mono hi.integral_prod_left.abs hi.abs.integral_prod_left he).trans ?_
  rw [← integral_prod _ hi.abs]
  refine (integral_mono_ae hi.abs hg hpt).trans ?_
  have hswap : Integrable (fun p : ℝ × ℝ => |coarse p.swap|) (phaseMeasure.prod phaseMeasure) :=
    coarse_int.swap.abs
  have hv : (∫ p, |coarse p.swap| ∂phaseMeasure.prod phaseMeasure) ≤ 12*10^13 := by
    rw [integral_prod _ hswap]
    exact (integral_prod_symm _ coarse_int.abs).symm.trans_le coarse_total
  unfold g
  rw [integral_add coarse_int.abs hswap]
  linarith only [hv,coarse_total]

end
end VortexM2.Axis
