import VortexM2.TailColumn
import VortexM2.PivotTrace

open Set MeasureTheory Filter
namespace VortexM2.Tail
noncomputable section
open Sector Axis
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}

variable {G : ℝ → ℝ} {Y : ℝ}

def momentA (m : ℕ) (G : ℝ → ℝ) (r : ℝ) := ∫ s in r..Real.pi, base m s (G s)
def momentB (m : ℕ) (G : ℝ → ℝ) (r : ℝ) := ∫ s in r..Real.pi, edge m s (G s)
def tail (m : ℕ) (G : ℝ → ℝ) (d t r : ℝ) :=
  coeff m d t * momentA m G r - sqPart d t * momentB m G r

theorem base_int (m : ℕ) (hG : Measurable G) (hc : Cap G Y 5) :
    Integrable (fun s => base m s (G s)) phaseMeasure := by
  refine (integrable_const (5*(3*Real.pi+2))).mono' (meas_inner hG hc
    (fun p => weight m p.2 * kernelU p.1 p.2) ?_) ?_
  · unfold kernelU kernelN weight; fun_prop
  filter_upwards [regular_ae 0] with s hs
  obtain ⟨ha,_,hk⟩ := hc s hs.1
  exact integrated ha hk hs.1.1 _ (by positivity) (fun _ hy => hu hs.1 hy.1.le)

theorem base_i (m : ℕ) (hG : Measurable G) (hc : Cap G Y 5) (hr : r ∈ Ioc 0 Real.pi) :
    IntervalIntegrable (fun s => base m s (G s)) volume r Real.pi := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.2]
  have hi : IntegrableOn (fun s => base m s (G s)) (Ioc 0 Real.pi) volume :=
    base_int m hG hc
  exact hi.mono_set (Ioc_subset_Ioc_left hr.1.le)

theorem edge_i (m : ℕ) (hG : Measurable G) (hc : Cap G Y 5) (hr : r ∈ Ioc 0 Real.pi) :
    IntervalIntegrable (fun s => edge m s (G s)) volume r Real.pi := by
  have hp := hr.1
  have he : Integrable (fun _ : ℝ => (3*Real.pi+2)/r)
      (volume.restrict (Ioc r Real.pi)) :=
    (continuous_const.intervalIntegrable r Real.pi).1
  have hi : Integrable (fun s => mass m s (G s)) (volume.restrict (Ioc r Real.pi)) := by
    refine he.mono' (Measurable.aestronglyMeasurable ?_) ?_
    · unfold mass weight kernelU kernelN
      fun_prop
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioc] with s hs
    have hx : s ∈ Ioc 0 Real.pi := ⟨hp.trans hs.1,hs.2⟩
    rw [Real.norm_eq_abs,le_div_iff₀ hp,mul_comm]
    exact (mul_le_mul_of_nonneg_right hs.1.le (abs_nonneg _)).trans (hu hx (hc s hx).1)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.2]
  exact hi.sub (continuous_const.intervalIntegrable r Real.pi).1

theorem column_i (m : ℕ) (hG : Measurable G) (hc : Cap G Y 5)
    (hr : r ∈ Ioc 0 Real.pi) (d t : ℝ) :
    IntervalIntegrable (fun s => column m d t s (G s)) volume r Real.pi ∧
      (∫ s in r..Real.pi, column m d t s (G s)) = tail m G d t r := by
  have ha := (base_i m hG hc hr).const_mul (coeff m d t)
  have hb := (edge_i m hG hc hr).const_mul (sqPart d t)
  refine ⟨ha.sub hb,?_⟩
  rw [tail,momentA,momentB,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub ha hb]
  rfl

end
end VortexM2.Tail
