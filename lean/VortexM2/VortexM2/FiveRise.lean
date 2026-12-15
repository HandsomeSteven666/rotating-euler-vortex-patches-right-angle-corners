import VortexM2.FiveExact

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}

theorem no_lift : mass 0 level liftCost ≤ 0 := by
  have h : (∫ y in (0:ℝ)..level, weight 5 y * liftCost y) =
      ∫ _ in (0:ℝ)..level, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le inside.1.le]
    intro y hy
    dsimp only
    rw [liftCost,abs_of_nonneg (sub_nonneg.mpr hy.2),
      abs_of_nonneg (sub_nonneg.mpr (hy.2.trans inside.2.le))]
    ring
  exact h.trans_le (by simp)

def liftPrim (y : ℝ) := -5*(y-level+5/2)*weight 5 y

theorem lift_deriv (y : ℝ) :
    HasDerivAt liftPrim (weight 5 y * (2*(y-level))) y := by
  convert (((((hasDerivAt_id' y).sub_const level).add_const (5/2)).const_mul (-5)).mul
    (dw 5 y)) using 1
  push_cast
  ring

theorem lift_le : mass level roof liftCost ≤ rise := by
  have h : (∫ y in level..roof, weight 5 y*liftCost y) =
      ∫ y in level..roof, weight 5 y*(2*(y-level)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le inside.2.le]
    intro y hy
    dsimp only
    rw [liftCost,abs_of_nonpos (sub_nonpos.mpr hy.1),abs_of_nonneg (sub_nonneg.mpr hy.2)]
    ring
  rw [mass,h,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => lift_deriv y)
    (mass_int (f := fun y => 2*(y-level)) (by fun_prop) _ _)]
  have ht := wT.2
  have hr := wR.1
  unfold liftPrim rise
  unfold roof at hr ⊢
  unfold level at ht ⊢
  linarith only [ht,hr]

def rho (y : ℝ) := Real.exp (-y)

theorem rho_range (hy : 0 ≤ y) : rho y ∈ Icc 0 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)⟩

theorem flux_id (y : ℝ) : kernelU Real.pi y = 2/(1+rho y) := by
  rw [kernelU,kernelN,Real.cos_pi,Real.sinh_eq,Real.cosh_eq,rho,Real.exp_neg]
  field_simp
  ring

theorem tilt_id (y : ℝ) : tilt y = 2*rho y*(1-rho y)/(1+rho y)^3 := by
  have he : kernelN Real.pi y = (1+Real.exp (-y))^2/(Real.exp (-y)*2) := by
    rw [← Barrier.N_form,kernelN,kernelN,Real.cosh_neg]
  have hh : Real.sinh y = (1-Real.exp (-y)^2)/(2*Real.exp (-y)) := by
    rw [Real.sinh_eq,Real.exp_neg]
    field_simp
    ring
  rw [tilt,he,hh,rho]
  field_simp
  ring

end
end VortexM2.Five
