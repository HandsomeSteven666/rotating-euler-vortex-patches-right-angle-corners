import VortexM2.FlatPoint
import VortexM2.LimitNear

open Set MeasureTheory Filter
namespace VortexM2.Flat
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ}

theorem extra_cost (h : Tiny d) :
    IntervalIntegrable (extra d) volume 0 (start d) ∧
    (∫ s in (0:ℝ)..start d, extra d s) ≤ 25000*d^2 := by
  have hd := h.angle.1
  have hp := h.mem.1
  have ha : 4*d ≤ start d := by linarith only [h.sub,hd]
  have hr := inter_eq_left.mpr (Ioc_subset_Ioc (le_refl (0:ℝ)) ha)
  have hi : IntervalIntegrable (fun s => nearWEnvelope (s/d)) volume 0 (4*d) := by
    have he := nearWEnvelope_integrable.comp_mul_left d⁻¹
    simpa only [div_eq_mul_inv,inv_inv,zero_mul,mul_zero,mul_comm] using he
  constructor
  · rw [extra,intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le,IntegrableOn,
      integrable_indicator_iff measurableSet_Ioc,IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioc,hr]
    exact (hi.const_mul (20*d)).1
  rw [extra,intervalIntegral.integral_of_le hp.le,integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,hr,
    ← intervalIntegral.integral_of_le (by positivity : 0 ≤ 4*d),
    intervalIntegral.integral_const_mul,nearWEnvelope_scale hd]
  have hc : 0 ≤ nearAngularCap := by unfold nearAngularCap;positivity
  linarith only [mul_le_mul_of_nonneg_right Limit.near_cost (sq_nonneg d),
    mul_nonneg hc (sq_nonneg d)]

theorem price (h : Tiny d) :
    IntervalIntegrable (cost d) volume 0 (start d) ∧
    (∫ s in (0:ℝ)..start d, cost d s) ≤ 1/10^12*d^2 := by
  have hd := h.angle.1
  have hp := h.mem.1
  obtain ⟨hi,he⟩ := extra_cost h
  have ha : IntervalIntegrable (fun _ : ℝ => 16000*d*start d) volume 0 (start d) :=
    continuous_const.intervalIntegrable _ _
  have hb := hi.const_mul (5*start d)
  refine ⟨ha.add hb,?_⟩
  unfold cost
  rw [intervalIntegral.integral_add ha hb,intervalIntegral.integral_const,
    smul_eq_mul,intervalIntegral.integral_const_mul]
  refine le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 5*start d))) ?_
  have hh : (16000*R^2+125000*R)*d ≤ 1/10^12 :=
    (mul_le_mul_of_nonneg_left (Tail.tiny hd h.large) (by norm_num [R])).trans (by norm_num [R])
  rw [start]
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg d)]

end
end VortexM2.Flat
