import VortexM2.FoldSwap

open Set MeasureTheory Filter
namespace VortexM2.Fold
noncomputable section
open Clip
variable {d s t y z x δ r a b : ℝ} {F P C : ℝ → ℝ} {m i j : ℕ}

theorem layer_meas (m : ℕ) (h : Ridge.Data F) (δ : ℝ) :
    Measurable (fun p : ℝ × ℝ => layer m F p.1 (width δ p.1) (width δ p.1) p.2) := by
  have hf := h.meas
  unfold layer kernel kernelN kernelDminus kernelDplus limit width Sector.weight
  fun_prop

theorem approx_meas (m : ℕ) (h : Ridge.Data F) (hp : Size P a) (δ : ℝ) :
    Measurable (approx m F P δ) := by
  have hf := h.meas
  have hl := layer_meas m h δ
  have hP := hp.meas
  have he : Measurable (fun p : ℝ × ℝ =>
      P p.1 * reduced m F p.1 (width δ p.1) (width δ p.1) p.2) := by
    unfold reduced
    apply (hP.comp measurable_fst).mul
    apply (measurable_snd.mul hl).sub
    unfold Sector.height Sector.weight kernelU kernelN
    fun_prop
  exact ((hP.mul measurable_id).mul
    (hl.stronglyMeasurable.integral_prod_right' (ν:=phaseMeasure)).measurable).sub
      (he.stronglyMeasurable.integral_prod_left' (μ:=phaseMeasure)).measurable

structure Gap (A B : ℝ → ℝ) (ε : ℝ) : Prop where
  exact_int : Integrable A phaseMeasure
  approx_int : Integrable B phaseMeasure
  bound : (∫ s, |A s - B s| ∂phaseMeasure) ≤ ε

theorem gap_of_eq (h : Ridge.Data F) (hp : Size P a) (hδ : 0 < δ)
    (hc : Integrable C phaseMeasure)
    (he : ∀ᵐ s ∂phaseMeasure, C s - approx m F P δ s =
      P s*s*(Scalar.total m F s-area m F s (width δ s) (width δ s)) -
        ∫ t, drift m F P δ (t,s) ∂phaseMeasure) :
    Gap C (approx m F P δ) (9*δ*a) := by
  have hi : Integrable (shifted m F P δ) phaseMeasure := (joint_int m h hp hδ).abs.integral_prod_right
  have hm := (hp.int.mul_const (4*δ)).add'' hi
  have hh : ∀ᵐ s ∂phaseMeasure,
      |C s - approx m F P δ s| ≤ major P s * (4*δ) + shifted m F P δ s := by
    filter_upwards [he,Sector.regular_ae 0] with s hs hx
    rw [hs]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (area_gap m h hδ hx.1) (abs_nonneg _)
    simpa only [Real.norm_eq_abs,shifted] using
      norm_integral_le_integral_norm (μ:=phaseMeasure) (fun t => drift m F P δ (t,s))
  have hd : Integrable (fun s => C s - approx m F P δ s) phaseMeasure := by
    refine hm.mono' (hc.aestronglyMeasurable.sub (approx_meas m h hp δ).aestronglyMeasurable) ?_
    exact hh.mono fun s hs => by rw [Real.norm_eq_abs]; exact hs
  refine ⟨hc,(hc.sub hd).congr (Eventually.of_forall fun s => sub_sub_cancel _ _),?_⟩
  refine (integral_mono_ae hd.abs hm hh).trans ?_
  rw [integral_add (hp.int.mul_const _) hi,integral_mul_const]
  linarith only [mul_le_mul_of_nonneg_right hp.bound (show 0 ≤ 4*δ by positivity),
    shifted_bound m h hp hδ]

end
end VortexM2.Fold
