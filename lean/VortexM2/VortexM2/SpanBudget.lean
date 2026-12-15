import VortexM2.SpanRatio

open Set MeasureTheory Filter
namespace VortexM2.Span
noncomputable section
open Sector Axis
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

variable {P : ℝ → ℝ}

def cost (P : ℝ → ℝ) (p : ℝ × ℝ) := (|P p.1| / 10^10) * |coarse p|

theorem cost_meas (hp : Size P) : Measurable (cost P) := by
  have h := hp.meas
  unfold cost coarse Motion.env kernelWEnvelope
  fun_prop

theorem cost_pos (P : ℝ → ℝ) (p : ℝ × ℝ) : 0 ≤ cost P p := by
  unfold cost
  positivity

theorem charge (P : ℝ → ℝ) (hd : d ∈ Ioc 0 Real.pi) :
    Integrable (fun s => cost P (d,s)) phaseMeasure ∧
    (∫ s, cost P (d,s) ∂phaseMeasure) ≤ 3000 * |P d| := by
  refine ⟨(coarse_row hd).1.abs.const_mul (|P d| / (10:ℝ)^10),?_⟩
  simp only [cost]
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (coarse_row hd).2
    (show 0 ≤ |P d| / 10^10 by positivity)).trans_eq (by ring)

theorem cost_total (hp : Size P) :
    Integrable (cost P) (phaseMeasure.prod phaseMeasure) ∧
    (∫ p, cost P p ∂phaseMeasure.prod phaseMeasure) ≤ 1092000 := by
  have hm := (cost_meas hp).aestronglyMeasurable (μ:=phaseMeasure.prod phaseMeasure)
  have ha := hp.int.const_mul (3000:ℝ)
  have hi : Integrable (cost P) (phaseMeasure.prod phaseMeasure) := by
    refine (integrable_prod_iff hm).mpr ⟨(regular_ae 0).mono fun _ hs => (charge P hs.1).1,?_⟩
    refine ha.mono' hm.norm.integral_prod_right' ?_
    filter_upwards [regular_ae 0] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Real.norm_of_nonneg (cost_pos P _)]
    exact (charge P hs.1).2
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  refine (integral_mono_ae hi.integral_prod_left ha
    ((regular_ae 0).mono fun _ hs => (charge P hs.1).2)).trans ?_
  rw [integral_const_mul]
  linarith only [hp.bound]

end
end VortexM2.Span
