import VortexM2.GramCheck
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals

open Set MeasureTheory
namespace VortexM2.Gram
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ}

open QPoly
variable (i : Dozen.Id)

theorem integral_area (p : P) : ∫ x in (0:ℝ)..1, eval p x = (area p : ℝ) := by
  simp_rw [eval_eq_sum]
  rw [intervalIntegral.integral_finset_sum]
  · unfold area
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_const_mul,integral_pow]
    norm_num [div_eq_mul_inv]
  · intro j _
    exact (continuous_const.mul (continuous_id.pow j)).intervalIntegrable _ _

theorem gram_cont : Continuous (eval (gram i)) := by
  have h (p : P) : Continuous (eval p) := by
    induction p with
    | nil => exact continuous_const
    | cons a p ih =>
      exact continuous_const.add (continuous_id.mul ih)
  exact h _

theorem gram_nonneg (x : ℝ) : 0 ≤ eval (gram i) x := by
  rw [gram_eval]
  positivity

def chart (s : ℝ) := (16/15) * Dozen.coord s
def slope (s : ℝ) := (4/15) / (s+1/4)^2

theorem chart_deriv (hs : s ∈ Icc 0 Real.pi) : HasDerivAt chart (slope s) s := by
  have h := (hasDerivAt_id' s).div ((hasDerivAt_id' s).add_const (1/4))
    (Dozen.shifted hs).ne'
  convert h.const_mul (16/15) using 1
  unfold slope
  ring

theorem chart_end : chart Real.pi ∈ Icc (0:ℝ) 1 := by
  unfold chart Dozen.coord
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [Real.pi_lt_d2]

theorem mass_chart :
    (∫ x in (0:ℝ)..chart Real.pi, eval (gram i) x) ≤ 140 := by
  refine (intervalIntegral.integral_mono_interval le_rfl chart_end.1 chart_end.2
    (Filter.Eventually.of_forall (fun x => gram_nonneg i x)) ((gram_cont i).intervalIntegrable _ _)).trans ?_
  rw [integral_area]
  exact_mod_cast checked i

end
end VortexM2.Gram
