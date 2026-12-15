import VortexM2.AxisProfiles
import VortexM2.MotionEnvelope
import VortexM2.MarginMoment

open Set MeasureTheory Filter
namespace VortexM2.Axis
noncomputable section
open Sector
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

def coarse (p : ℝ × ℝ) := 10^10 * (4*Motion.env p.1 p.2 + 100)

theorem const_int (c : ℝ) : Integrable (fun _ : ℝ => c) phaseMeasure :=
  (continuous_const.intervalIntegrable 0 Real.pi).1

theorem const_value (c : ℝ) : (∫ _ : ℝ, c ∂phaseMeasure) = Real.pi*c := by
  rw [phaseMeasure,← intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero]

theorem coarse_row (hd : d ∈ Ioc 0 Real.pi) :
    Integrable (fun s => coarse (d,s)) phaseMeasure ∧
    (∫ s, |coarse (d,s)| ∂phaseMeasure) ≤ 3*10^13 := by
  have hi : Integrable (Motion.env d) phaseMeasure := (Motion.env_int hd).1
  refine ⟨((hi.const_mul 4).add (const_int 100)).const_mul _,?_⟩
  have he (s : ℝ) : |coarse (d,s)| = 10^10 * (4*Motion.env d s + 100) := by
    have h : 0 ≤ Motion.env d s := kernelWEnvelope_nonneg _ _ _ _ (by norm_num)
    exact abs_of_nonneg (show 0 ≤ 10^10 * (4*Motion.env d s + 100) by positivity)
  simp_rw [he]
  rw [integral_const_mul,integral_add (hi.const_mul 4) (const_int 100),integral_const_mul,
    const_value]
  have hh : (∫ s, Motion.env d s ∂phaseMeasure) ≤ 600 := (Motion.env_int hd).2
  linarith only [hh,Real.pi_lt_four]

theorem coarse_int : Integrable coarse (phaseMeasure.prod phaseMeasure) := by
  have hf : Measurable coarse := by
    unfold coarse Motion.env kernelWEnvelope
    fun_prop
  have hm := hf.aestronglyMeasurable (μ:=phaseMeasure.prod phaseMeasure)
  refine (integrable_prod_iff hm).mpr ⟨(regular_ae 0).mono fun _ hs => (coarse_row hs.1).1,?_⟩
  refine (const_int (3*10^13)).mono' hm.norm.integral_prod_right' ?_
  filter_upwards [regular_ae 0] with s hs
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [Real.norm_eq_abs]
  exact (coarse_row hs.1).2

theorem coarse_total : (∫ p, |coarse p| ∂phaseMeasure.prod phaseMeasure) ≤ 12*10^13 := by
  rw [integral_prod _ coarse_int.abs]
  refine (integral_mono_ae coarse_int.abs.integral_prod_left (const_int (3*10^13))
    ((regular_ae 0).mono fun _ hs => (coarse_row hs.1).2)).trans ?_
  rw [const_value]
  linarith only [Real.pi_lt_four]

end
end VortexM2.Axis
