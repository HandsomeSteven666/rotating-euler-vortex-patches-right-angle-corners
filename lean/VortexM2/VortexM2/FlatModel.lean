import VortexM2.FlatBudget

open Set MeasureTheory Filter
namespace VortexM2.Flat
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ}

abbrev chart := Ioc (0:ℝ) (1/127)

def special (P : ℝ → ℝ) (z : ℝ) := ∫ u in (0:ℝ)..R, localModel P z u

theorem model_meas (hg : Frame P G Y) (hz : z ∈ chart) :
    AEStronglyMeasurable (localModel P z) (volume.restrict (Ioc 0 R)) := by
  let A := {w : ℝ × ℝ | 0 < w.2 ∧ w.2 ≤ w.1*profile P z w.1}
  let f := fun w : ℝ × ℝ => M2Tail.euclidean (mellinQ P z) w.1 w.2
  have hm := hg.cont.measurable
  have ha : MeasurableSet A := by
    unfold A
    refine (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd ?_)
    unfold profile mellinQ shift
    fun_prop
  have hf : Measurable f := by
    unfold f M2Tail.euclidean
    fun_prop
  have hi : StronglyMeasurable (fun u => ∫ v : ℝ, A.indicator f (u,v)) :=
    (hf.indicator ha).stronglyMeasurable.integral_prod_right'
  apply hi.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioc] with u hu
  have hh : 0 ≤ u * profile P z u :=
    mul_nonneg hu.1.le (q_bound hg (shift_range hz (Real.log_le_log hu.1 hu.2))).1
  rw [localModel,M2Tail.column,intervalIntegral.integral_of_le hh,← integral_indicator measurableSet_Ioc]
  rfl

theorem model_error (hg : Frame P G Y) (hl : Lip P) (h : Tiny d) :
    IntervalIntegrable (localModel P (centerZ d)) volume 0 R ∧
    |localIntegral G d - special P (centerZ d)| ≤ 1/10^12 := by
  have hi := (slice_int hg h).1
  have hj := model_meas hg h.zsmall
  have hk := (hull_price.1.const_mul (42*start d)).1
  have hh : ∀ᵐ u ∂volume.restrict (Ioc 0 R), u ≠ 1 := ae_restrict_of_ae (by rw [ae_iff];simp)
  have he : ∀ᵐ u ∂volume.restrict (Ioc 0 R),
      |slice G d u - localModel P (centerZ d) u| ≤ 42*start d*hull u := by
    filter_upwards [hh,ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioc] with u hn hu
    exact movement hg hl h hu hn
  have hf := transfer hi hj hk he
  have hb := drift_cost h
  rw [intervalIntegral.integral_of_le rp.le] at hb
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le rp.le,localIntegral,special,
    intervalIntegral.integral_of_le rp.le,intervalIntegral.integral_of_le rp.le]
  exact ⟨hf.1,hf.2.trans hb⟩

def model (m : ℕ) (P G : ℝ → ℝ) (z : ℝ) := special P z + scalar m P G z

theorem total_error (hg : Frame P G Y) (hl : Lip P) (hm : m = 2 ∨ m = 3) (h : Tiny d) :
    |Pivot.total m G d - model m P G (centerZ d)| ≤ 3/10^12 := by
  have ha := approximation hg hm h
  have hb := (model_error hg hl h).2
  rw [value] at ha
  rw [model,abs_le]
  constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hb).1,(abs_le.mp hb).2]

end
end VortexM2.Flat
