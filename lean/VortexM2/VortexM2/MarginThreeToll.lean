import VortexM2.MarginMajor

open Set MeasureTheory
namespace VortexM2.Margin
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ} {m r : ℕ} {T : Op} {F : ℝ → ℝ} {Z : ℝ}

open Gram

def node (j : ℕ) := (j:ℝ) / 28
def piece (j : ℕ) : ℚ :=
  let a := (j:ℚ)/28
  let b := ((j:ℚ)+1)/28
  (1/28)*(8/7 * max |a^2+4*a-13/2| |b^2+4*b-13/2| *
    (b/(b+1/4)) * ((min (22/7) (min (11/7+(7/10)*a) (11/14+(7/5)*a)))/(a+1/4)))

theorem grid_le : (∑ j ∈ Finset.range 88, piece j) ≤ 23 := by decide +kernel

theorem ordered (j : ℕ) : 0 ≤ node j ∧ node j ≤ node (j+1) := by
  unfold node
  push_cast
  constructor
  · positivity
  linarith

theorem piece_le (j : ℕ) : (∫ x in node j..node (j+1), major x) ≤ (piece j:ℝ) := by
  obtain ⟨ha,hb⟩ := ordered j
  refine (intervalIntegral.integral_mono_on hb (major_cont ha hb)
    (continuous_const.intervalIntegrable _ _) (fun _ hx => major_le ha hx)).trans_eq ?_
  rw [intervalIntegral.integral_const,smul_eq_mul,
    show node (j+1)-node j = 1/28 by unfold node;push_cast;ring]
  unfold piece upper num rise drop cap line node
  push_cast
  rfl

theorem major_sum : (∫ s in (0:ℝ)..Real.pi, major s) ≤ 23 := by
  have he : Real.pi ≤ node 88 := by unfold node;norm_num;linarith only [Gram.pi]
  refine (intervalIntegral.integral_mono_interval le_rfl Real.pi_pos.le he
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact major_pos hs.1.le) (major_cont le_rfl (Real.pi_pos.le.trans he))).trans ?_
  have hi (j : ℕ) (_ : j < 88) := major_cont (ordered j).1 (ordered j).2
  rw [show (0:ℝ) = node 0 by norm_num [node],← intervalIntegral.sum_integral_adjacent_intervals hi]
  refine (Finset.sum_le_sum (fun j _ => piece_le j)).trans ?_
  exact_mod_cast grid_le

theorem reduced_three : (∫ s, |toll Solo.ratio s| ∂phaseMeasure) ≤ 23 := by
  have hc : ContinuousOn Solo.ratio (Icc 0 Real.pi) := by
    unfold Solo.ratio
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro t ht
    have := ht.1
    positivity
  refine (integral_mono_ae (toll_int hc).abs (major_cont le_rfl Real.pi_pos.le).1
    ((Sector.regular_ae 0).mono fun _ hs => major_upper hs.1)).trans ?_
  rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
  exact major_sum

#print axioms grid_le
#print axioms reduced_three

end
end VortexM2.Margin
