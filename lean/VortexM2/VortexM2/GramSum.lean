import VortexM2.GramTiles

open Set MeasureTheory
namespace VortexM2.Gram
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ}

def left (j : ℕ) := (j:ℝ) / 20
def tile (j : ℕ) : ℚ :=
  let a := (j:ℚ)/20
  let b := ((j:ℚ)+1)/20
  (1/20)*(8/7 * max |a^2+4*a-13/2| |b^2+4*b-13/2| *
    (b/(b+1/4)) * ((11/7+(7/10)*a)/(a+1/4)))

theorem sum_le : (∑ j ∈ Finset.range 63, tile j) ≤ 28 := by decide +kernel

theorem order (j : ℕ) : 0 ≤ left j ∧ left j ≤ left (j+1) := by
  unfold left
  push_cast
  constructor
  · positivity
  linarith

theorem tile_le (j : ℕ) : (∫ x in left j..left (j+1), front x) ≤ (tile j:ℝ) := by
  obtain ⟨ha,hb⟩ := order j
  refine (intervalIntegral.integral_mono_on hb (front_cont ha hb)
    (continuous_const.intervalIntegrable _ _) (fun _ hx => front_le ha hx)).trans_eq ?_
  rw [intervalIntegral.integral_const,smul_eq_mul,
    show left (j+1)-left j = 1/20 by unfold left;push_cast;ring]
  unfold tile ceil num rise fall line left
  push_cast
  rfl

theorem front_sum : (∫ s in (0:ℝ)..Real.pi, front s) ≤ 28 := by
  have he : Real.pi ≤ left 63 := by unfold left;norm_num;linarith only [pi]
  refine (intervalIntegral.integral_mono_interval le_rfl Real.pi_pos.le he
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact front_pos hs.1.le) (front_cont le_rfl (Real.pi_pos.le.trans he))).trans ?_
  have hi (j : ℕ) (_ : j < 63) := front_cont (order j).1 (order j).2
  rw [show (0:ℝ) = left 0 by norm_num [left],← intervalIntegral.sum_integral_adjacent_intervals hi]
  refine (Finset.sum_le_sum (fun j _ => tile_le j)).trans ?_
  exact_mod_cast sum_le

theorem toll_three : (∫ s, |toll Solo.ratio s| ∂phaseMeasure) ≤ 28 := by
  have hc : ContinuousOn Solo.ratio (Icc 0 Real.pi) := by
    unfold Solo.ratio
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro t ht
    have := ht.1
    positivity
  refine (integral_mono_ae (toll_int hc).abs (front_cont le_rfl Real.pi_pos.le).1
    ((Sector.regular_ae 0).mono fun _ hs => front_upper hs.1)).trans ?_
  rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
  exact front_sum

#print axioms sum_le
#print axioms toll_three

end
end VortexM2.Gram
