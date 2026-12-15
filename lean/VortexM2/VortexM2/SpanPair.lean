import VortexM2.SpanBudget

open Set MeasureTheory Filter
namespace VortexM2.Span
noncomputable section
open Sector Axis
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

variable {P : ℝ → ℝ}

theorem scaled (hm : 2 ≤ m) (hf : Ridge.Data F) (P : ℝ → ℝ)
    (hd : d ∈ Ioc 0 Real.pi) (hs : Regular d s) :
    |Margin.base m F P d s| ≤ cost P (d,s) ∧
    |P d * (s * Low.density m F d s)| ≤ cost P (d,s) := by
  let Q : ℝ → ℝ := fun _ => 10^10
  have hq : SmallRatio Q := ⟨measurable_const,fun _ _ => by norm_num [Q]⟩
  obtain ⟨ha,hb⟩ := coarse_point hm hf hq hd hs
  have hc : 0 ≤ |P d| / 10^10 := by positivity
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ha hc)
    rw [← abs_of_nonneg hc,← abs_mul,Margin.base,Margin.base]
    simp only [Q,abs_mul,abs_div,abs_abs,abs_of_pos (by norm_num : (0:ℝ) < 10^10)]
    ring
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb hc)
  simp only [Q,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 10^10)]
  ring

theorem pair_scaled (hm : 2 ≤ m) (hf : Ridge.Data F) (P : ℝ → ℝ)
    (hd : d ∈ Ioc 0 Real.pi) (hs : Regular d s) :
    |Margin.integralTerm m F P d s| ≤ cost P (d,s) + cost P (s,d) := by
  have ht : Regular s d := ⟨hd,Ne.symm hs.2.1,fun h => hs.2.2 (by linarith only [h])⟩
  have he : Margin.integralTerm m F P d s =
      Margin.base m F P d s - P s * (d * Low.density m F s d) := by
    change _ = Margin.base m F P d s - P s * (d * (Margin.w m F d *
      (Margin.W F s d - 2 * height m (F s) * kernelU d (F d))))
    rw [Margin.reverse F d s]
    unfold Margin.integralTerm Margin.base
    ring
  rw [he]
  exact (abs_sub _ _).trans (add_le_add (scaled hm hf P hd hs).1
    (scaled hm hf P hs.1 ht).2)

theorem mixed_bound (hm : 2 ≤ m) (hf : Ridge.Data F) (hp : Size P) :
    Integrable (Margin.mixed m F P) phaseMeasure ∧
    (∫ s, |Margin.mixed m F P s| ∂phaseMeasure) ≤ 2184000 := by
  let f := fun p : ℝ × ℝ => Margin.integralTerm m F P p.1 p.2
  have hmeas : Measurable f := by
    have hg := hf.meas
    have hP := hp.meas
    unfold f Margin.integralTerm Margin.w Margin.W Margin.value height weight kernelW
      kernelDminus kernelDplus kernelU kernelN
    fun_prop
  obtain ⟨hcost,htotal⟩ := cost_total hp
  let g := fun p : ℝ × ℝ => cost P p + cost P p.swap
  have hg : Integrable g (phaseMeasure.prod phaseMeasure) := hcost.add hcost.swap
  have hpt : ∀ᵐ p ∂phaseMeasure.prod phaseMeasure, |f p| ≤ g p := by
    simp_rw [← Real.norm_eq_abs (f _)]
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hmeas.norm
      (show Measurable g by
        have hv := cost_meas hp
        unfold g
        fun_prop))).mpr
    filter_upwards [regular_ae 0] with s hs
    filter_upwards [regular_ae s] with t ht
    rw [Real.norm_eq_abs]
    exact pair_scaled hm hf P hs.1 ht
  have hi : Integrable f (phaseMeasure.prod phaseMeasure) := by
    refine hg.mono' hmeas.aestronglyMeasurable ?_
    exact hpt.mono fun p hx => by rw [Real.norm_eq_abs]; exact hx
  refine ⟨hi.integral_prod_left,?_⟩
  have he (s : ℝ) : |Margin.mixed m F P s| ≤ ∫ t, |f (s,t)| ∂phaseMeasure := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=phaseMeasure) (fun t => f (s,t))
  refine (integral_mono hi.integral_prod_left.abs hi.abs.integral_prod_left he).trans ?_
  rw [← integral_prod _ hi.abs]
  refine (integral_mono_ae hi.abs hg hpt).trans ?_
  have hswap : Integrable (fun p : ℝ × ℝ => cost P p.swap) (phaseMeasure.prod phaseMeasure) :=
    hcost.swap
  have hv : (∫ p, cost P p.swap ∂phaseMeasure.prod phaseMeasure) ≤ 1092000 := by
    rw [integral_prod _ hswap]
    exact (integral_prod_symm _ hcost).symm.trans_le htotal
  unfold g
  rw [integral_add hcost hswap]
  linarith only [hv,htotal]

end
end VortexM2.Span
