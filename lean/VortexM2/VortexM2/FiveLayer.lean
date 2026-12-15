import VortexM2.FivePartial

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

def fee (y : ℝ) := (1-y/3)*(4*width*cover y)
def toll := (Ioc (0:ℝ) edge).indicator fee
abbrev tollValue : ℝ := 22483/150000

theorem at_layer (hg : Monotone G) (ht : gate ≤ t) (hy : y ∈ Ioc 0 t)
    (hne : t ≠ y) :
    layer 5 G t Real.pi y ≤ 4*Real.pi*(weight 5 y*y) + toll y := by
  obtain ⟨r,hr,he⟩ := layer_eq 5 hg t y
  have hc := kernelW_angle_continuous Real.pi t y hy.1 hne
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 r) (hc.intervalIntegrable r Real.pi)
  rw [kernelW_angle_mean _ _ _ hy.1 hne,min_eq_right hy.2] at h
  have hh := miss hr ht hy.1 hne
  have hu : weight 5 y * (-(∫ s in (0:ℝ)..r, kernelW Real.pi t s y)) ≤ toll y := by
    apply (mul_le_mul_of_nonneg_left hh (Vertical.wpos _ _).le).trans
    rcases le_or_gt y edge with h|h
    · rw [if_pos h,toll,indicator_of_mem (show y ∈ Ioc 0 edge from ⟨hy.1,h⟩)]
      exact mul_le_mul_of_nonneg_right (weight_line ⟨hy.1.le,h⟩)
        (mul_nonneg (by unfold width; positivity) (cover_pos h))
    rw [if_neg h.not_le,mul_zero,toll,indicator_of_not_mem
      (show y ∉ Ioc 0 edge from fun e => h.not_le e.2)]
  rw [he,tail]
  linarith only [hu,congrArg (fun z => weight 5 y*z) h]

def prim (y : ℝ) := 4*width*(217/200*y - (217/200/3+67/50)/2*y^2+67/50/9*y^3)

theorem prim_deriv (y : ℝ) : HasDerivAt prim (fee y) y := by
  convert (((((hasDerivAt_id' y).const_mul (217/200)).sub
    ((hasDerivAt_pow 2 y).const_mul ((217/200/3+67/50)/2))).add
      ((hasDerivAt_pow 3 y).const_mul (67/50/9))).const_mul (4*width)) using 1
  norm_num [fee,cover]
  ring

theorem fee_int (ht : gate ≤ t) : Integrable toll (heightMeasure t) ∧
    (∫ y, toll y ∂heightMeasure t) = 4*Real.pi*tollValue := by
  have he := inter_eq_left.mpr (Ioc_subset_Ioc_right (a := (0:ℝ))
    (show edge ≤ t by exact (by norm_num [edge,gate] : edge ≤ gate).trans ht))
  have hc : Continuous fee := by unfold fee cover; fun_prop
  have hp : 0 ≤ edge := by norm_num [edge]
  unfold toll heightMeasure
  constructor
  · rw [integrable_indicator_iff measurableSet_Ioc,IntegrableOn,Measure.restrict_restrict
      measurableSet_Ioc,he]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hp).mp (hc.intervalIntegrable _ _)
  rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,he,
    ← intervalIntegral.integral_of_le hp,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => prim_deriv x) (hc.intervalIntegrable _ _)]
  unfold prim width edge tollValue
  ring

end
end VortexM2.Five
