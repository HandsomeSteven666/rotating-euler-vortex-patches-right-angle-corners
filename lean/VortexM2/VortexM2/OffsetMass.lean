import VortexM2.ExchangeBias
import VortexM2.GramArea

open Set MeasureTheory Filter
namespace VortexM2.Offset
noncomputable section
open Sector Exchange
variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ} {F P C : ℝ → ℝ}

open QPoly

def mass (P : ℝ → ℝ) := ∫ t, P t ∂phaseMeasure

def areaTo (p : QPoly.P) (x : ℝ) :=
  ∑ j ∈ Finset.range p.length, (p.getD j 0 : ℝ) * (x^(j+1) / ((j:ℝ)+1))

theorem integrate (p : QPoly.P) (x : ℝ) :
    (∫ y in (0:ℝ)..x, eval p y) = areaTo p x := by
  simp_rw [eval_eq_sum]
  rw [intervalIntegral.integral_finset_sum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul,integral_pow]
    simp
  intro j _
  exact (continuous_const.mul (continuous_id.pow j)).intervalIntegrable _ _

def mass2 (i : Dozen.Id) := (15/4096)*areaTo (Gram.base i) (Gram.chart Real.pi)

theorem mass_two (i : Dozen.Id) : mass (Dozen.ratio i) = mass2 i := by
  have hc : ContinuousOn Gram.slope (uIcc 0 Real.pi) := by
    rw [uIcc_of_le Real.pi_pos.le]
    exact continuousOn_const.div ((continuousOn_id.add continuousOn_const).pow 2)
      (fun s hs => pow_ne_zero _ (Dozen.shifted hs).ne')
  have he (p : QPoly.P) : Continuous (eval p) := by
    induction p with
    | nil => exact continuous_const
    | cons a p ih => exact continuous_const.add (continuous_id.mul ih)
  have h := intervalIntegral.integral_comp_mul_deriv (f:=Gram.chart)
    (fun s hs => Gram.chart_deriv (by rwa [uIcc_of_le Real.pi_pos.le] at hs)) hc
      (he (Gram.base i))
  rw [show Gram.chart 0 = 0 by simp [Gram.chart,Dozen.coord]] at h
  rw [mass,mass2,phaseMeasure,← intervalIntegral.integral_of_le Real.pi_pos.le,
    ← integrate,← h,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hu : (65/32)*Gram.chart t-1 = Dozen.arg t := by unfold Gram.chart Dozen.arg;ring
  simp only [Function.comp_apply,Gram.base_eval,hu,Dozen.ratio,Gram.slope]
  rw [div_mul_eq_div_div]
  ring

def primitive3 (t : ℝ) :=
  (t + 7/2*Real.log (t+1/4) + 119/16*(t+1/4)⁻¹)/11

def mass3 := primitive3 Real.pi - primitive3 0

theorem primitive3_deriv (ht : t ∈ Icc 0 Real.pi) :
    HasDerivAt primitive3 (Solo.ratio t) t := by
  have hn := (Dozen.shifted ht).ne'
  have hd := (hasDerivAt_id' t).add_const (1/4)
  convert (((hasDerivAt_id' t).add ((hd.log hn).const_mul (7/2))).add
    ((hd.inv hn).const_mul (119/16))).div_const 11 using 1
  unfold Solo.ratio
  set a := t+1/4 with ha
  have h : a ≠ 0 := hn
  rw [show t = a-1/4 by linarith only [ha]]
  field_simp
  ring

theorem mass_three : mass Solo.ratio = mass3 := by
  rw [mass,phaseMeasure,← intervalIntegral.integral_of_le Real.pi_pos.le]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=primitive3)
  · rw [uIcc_of_le Real.pi_pos.le]
    exact fun _ ht => primitive3_deriv ht
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le Real.pi_pos.le]
  exact solo_cont

end
end VortexM2.Offset
