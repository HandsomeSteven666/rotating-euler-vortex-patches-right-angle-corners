import VortexM2.ArchLog

open Set MeasureTheory Filter
namespace VortexM2.Arch
open Band Sector Source Wedge
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w : ℝ} {G L U : ℝ → ℝ}

open Barrier

theorem N_log (y : ℝ) :
    Real.log (kernelN Real.pi y) = 2*Real.log (1+Real.exp (-y))+y-Real.log 2 := by
  have h := log_form (-y)
  rw [show kernelN Real.pi (-y) = kernelN Real.pi y by rw [kernelN,kernelN,Real.cosh_neg],
    sub_neg_eq_add] at h
  exact h

theorem U_mid (y : ℝ) : kernelU Real.pi y = 2/(1+Real.exp (-y)) := by
  rw [U_form,Real.exp_neg]
  field_simp
  ring

theorem U_upper (y : ℝ) : kernelU Real.pi y ≤ 2 := by
  rw [U_mid,div_le_iff₀ (by positivity)]
  linarith only [Real.exp_pos (-y)]

theorem C_log (x y : ℝ) : Real.log (Real.cosh (x-y)) =
    Real.log (1+Real.exp (2*x)*Real.exp (-y)^2)+y-x-Real.log 2 := by
  have h : Real.cosh (x-y) = (1+Real.exp (2*x)*Real.exp (-y)^2)*Real.exp (y-x)/2 := by
    rw [add_mul,one_mul,mul_assoc,pow_two,← Real.exp_add,← Real.exp_add,← Real.exp_add,
      show 2*x+((-y+-y)+(y-x))=x-y by ring,Real.cosh_eq,neg_sub,add_comm]
  rw [h,Real.log_div (by positivity) (by norm_num : (2:ℝ) ≠ 0),
    Real.log_mul (by positivity) (by positivity),Real.log_exp]
  ring

def saving (k y : ℝ) := k + Real.log (kernelN Real.pi y) -
  Real.log (Real.cosh (k-y)) - k*kernelU Real.pi y

theorem credits (hy : 0 ≤ y) :
    ded0 (Real.exp (-y)) ≤ saving 0 y ∧ ded1 (Real.exp (-y)) ≤ saving 1 y := by
  have hx : Real.exp (-y) ∈ Icc 0 1 := ⟨(Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)⟩
  constructor
  · apply (rebate0 hx).trans_eq
    rw [saving,N_log,C_log,mul_zero,Real.exp_zero,one_mul]
    ring
  apply (rebate1 hx).trans_eq
  rw [saving,N_log,C_log,mul_one,U_mid]
  field_simp
  ring

end
end VortexM2.Arch
