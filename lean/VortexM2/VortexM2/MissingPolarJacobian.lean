import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Set MeasureTheory
namespace VortexM2

theorem radial_log_substitution (f : ℝ → ℝ) (g : ℝ) (hg : 0 ≤ g)
    (hf : ContinuousOn f (Icc (Real.exp (-(g/2))) 1)) :
    (∫ r in Real.exp (-(g/2))..1, r*f r) =
      (1/2) * ∫ y in (0 : ℝ)..g, Real.exp (-y)*f (Real.exp (-(y/2))) := by
  let R := fun y : ℝ => Real.exp (-(y/2))
  let R' := fun y : ℝ => -(1/2) * R y
  let F := fun r : ℝ => r*f r
  have hD (y : ℝ) : HasDerivAt R (R' y) y := by
    have h := (((hasDerivAt_id y).div_const 2).neg).exp
    convert h using 1; simp only [R, R', neg_div, one_div, mul_comm, id_eq]
  have hC : Continuous R' := by dsimp [R',R]; fun_prop
  have him : R '' uIcc (0 : ℝ) g ⊆ Icc (Real.exp (-(g/2))) 1 := by
    rintro r ⟨y, hy, rfl⟩
    rw [uIcc_of_le hg] at hy
    refine ⟨Real.exp_le_exp.mpr (by linarith [hy.2]), ?_⟩
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith [hy.1])
  have hF : ContinuousOn F (R '' uIcc (0 : ℝ) g) :=
    (continuous_id.continuousOn.mul hf).mono him
  have hs := intervalIntegral.integral_comp_mul_deriv'
    (a := (0 : ℝ)) (b := g) (f := R) (f' := R') (g := F)
    (fun y _ => hD y) hC.continuousOn hF
  have he (y : ℝ) : F (R y) * R' y = -(1/2) * (Real.exp (-y)*f (R y)) := by
    have hh : R y * R y = Real.exp (-y) := by
      unfold R
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      F (R y) * R' y = -(1/2) * ((R y * R y) * f (R y)) := by
        dsimp only [F,R']
        ring
      _ = _ := by rw [hh]
  simp only [Function.comp_apply, he, intervalIntegral.integral_const_mul,
    F, R, zero_div, neg_zero, Real.exp_zero] at hs
  rw [intervalIntegral.integral_symm]
  linarith

theorem angular_half_cell_substitution (f : ℝ → ℝ) :
    (∫ s in (0 : ℝ)..(Real.pi/2), f s) =
      (1/2)*∫ s in (0 : ℝ)..Real.pi, f (s/2) := by
  have h := intervalIntegral.integral_comp_div (f := f) (a := (0 : ℝ))
    (b := Real.pi) (c := (2 : ℝ)) (by norm_num)
  simp only [zero_div, smul_eq_mul] at h
  linarith

#print axioms radial_log_substitution
#print axioms angular_half_cell_substitution
end VortexM2
