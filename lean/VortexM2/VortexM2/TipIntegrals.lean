import VortexM2.TipPoint

open Set MeasureTheory Filter
namespace VortexM2.Tip
open Sector Band
noncomputable section
variable {m : ℕ} {d s y t z : ℝ}

theorem onPhase {a b : ℝ} {f : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi)
    (hi : IntervalIntegrable f volume a b) :
    Integrable ((Ioc a b).indicator f) phaseMeasure ∧
    (∫ s, (Ioc a b).indicator f s ∂phaseMeasure) = ∫ s in a..b, f s := by
  have he := inter_eq_left.mpr (Ioc_subset_Ioc ha hb)
  unfold phaseMeasure
  constructor
  · rw [integrable_indicator_iff measurableSet_Ioc,IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioc,he]
    exact hi.1
  rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,he,
    intervalIntegral.integral_of_le hab]

theorem core_int (d : ℝ) :
    IntervalIntegrable (core d) volume 0 d ∧
    (∫ s in (0:ℝ)..d, core d s) = -6*d := by
  have h1 : IntervalIntegrable (fun _ => Real.log d) volume 0 d := continuous_const.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun _ => (-2:ℝ)) volume 0 d := continuous_const.intervalIntegrable _ _
  have h3 := (intervalIntegral.intervalIntegrable_log'.sub h1).const_mul (4:ℝ)
  refine ⟨h2.add h3,?_⟩
  unfold core
  rw [intervalIntegral.integral_add h2 h3,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_log' h1,integral_log,
    intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
  ring

theorem powers {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun s : ℝ => s⁻¹) volume a b ∧
    IntervalIntegrable (fun s : ℝ => (s^2)⁻¹) volume a b ∧
    (∫ s in a..b, (s^2)⁻¹) ≤ a⁻¹ := by
  have hp (x : ℝ) (hx : x ∈ uIcc a b) := (lt_min ha hb).trans_le hx.1
  have h : ContinuousOn (fun s : ℝ => (s^2)⁻¹) (uIcc a b) := by
    intro s hs
    exact ((continuous_pow 2).continuousAt.inv₀ (pow_ne_zero 2 (hp s hs).ne')).continuousWithinAt
  refine ⟨(continuousOn_id.inv₀ (fun s hs => (hp s hs).ne')).intervalIntegrable,
    h.intervalIntegrable,?_⟩
  have hh : (∫ s in a..b, (s^2)⁻¹) = -(b⁻¹) - (-a⁻¹) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => -(s⁻¹)) _ h.intervalIntegrable
    intro s hs
    convert (hasDerivAt_inv (hp s hs).ne').neg using 1
    ring
  linarith only [hh,inv_pos.mpr hb]

end
end VortexM2.Tip
