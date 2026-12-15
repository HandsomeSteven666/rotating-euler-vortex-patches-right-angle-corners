import VortexM2.FoldLocal

open Set MeasureTheory Filter
namespace VortexM2.Fold
noncomputable section
open Clip
variable {d s t y z x δ r a b : ℝ} {F P C : ℝ → ℝ} {m i j : ℕ}

def major (P : ℝ → ℝ) (d : ℝ) := |P d * d|

structure Size (P : ℝ → ℝ) (a : ℝ) : Prop where
  meas : Measurable P
  int : Integrable (major P) phaseMeasure
  bound : (∫ d, major P d ∂phaseMeasure) ≤ a

theorem slice_int (m : ℕ) (h : Ridge.Data F) (hp : Size P a)
    (hδ : 0 < δ) (hd : d ∈ Ioc 0 Real.pi) :
    Integrable (fun s => drift m F P δ (d,s)) phaseMeasure := by
  have hm := (drift_meas m h hp.meas δ).comp (measurable_const (a:=d) |>.prodMk measurable_id)
  refine ((env_int m h hδ hd).const_mul (major P d)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [Sector.regular_ae d] with s hs
  rw [Real.norm_eq_abs]
  exact drift_le m P h hδ hd hs

theorem slice_le (m : ℕ) (h : Ridge.Data F) (hp : Size P a)
    (hδ : 0 < δ) (hd : d ∈ Ioc 0 Real.pi) :
    (∫ s, |drift m F P δ (d,s)| ∂phaseMeasure) ≤ major P d * (5*δ) := by
  refine (integral_mono_ae (slice_int m h hp hδ hd).abs
    ((env_int m h hδ hd).const_mul (major P d))
    ((Sector.regular_ae d).mono fun _ hs => drift_le m P h hδ hd hs)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (env_le m h hδ hd) (abs_nonneg _)

theorem joint_int (m : ℕ) (h : Ridge.Data F) (hp : Size P a) (hδ : 0 < δ) :
    Integrable (drift m F P δ) (phaseMeasure.prod phaseMeasure) := by
  have hm := (drift_meas m h hp.meas δ).aestronglyMeasurable
    (μ:=phaseMeasure.prod phaseMeasure)
  apply (integrable_prod_iff hm).mpr
  refine ⟨(Sector.regular_ae 0).mono (fun _ hs => slice_int m h hp hδ hs.1),?_⟩
  refine (hp.int.mul_const (5*δ)).mono' hm.norm.integral_prod_right' ?_
  filter_upwards [Sector.regular_ae 0] with d hd
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [Real.norm_eq_abs]
  exact slice_le m h hp hδ hd.1

def shifted (m : ℕ) (F P : ℝ → ℝ) (δ s : ℝ) := ∫ t, |drift m F P δ (t,s)| ∂phaseMeasure

theorem shifted_bound (m : ℕ) (h : Ridge.Data F) (hp : Size P a) (hδ : 0 < δ) :
    (∫ s, shifted m F P δ s ∂phaseMeasure) ≤ a*(5*δ) := by
  have hi := (joint_int m h hp hδ).abs
  unfold shifted
  rw [← integral_prod_symm _ hi,integral_prod _ hi]
  refine (integral_mono_ae hi.integral_prod_left (hp.int.mul_const (5*δ))
    ((Sector.regular_ae 0).mono fun _ hs => slice_le m h hp hδ hs.1)).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hp.bound (by positivity)

end
end VortexM2.Fold
