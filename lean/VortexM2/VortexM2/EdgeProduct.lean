import VortexM2.EdgeBelow

open Set MeasureTheory Filter
namespace VortexM2.Edge
open Sector Band Wedge Vertical
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

theorem product (r x v : ℝ) :
    kernelN (r+x) v * kernelN (r-x) v =
      (Real.cosh v*Real.cos x - Real.cos r)^2 + (Real.sinh v*Real.sin x)^2 ∧
    kernelN (r+x) v * kernelN (r-x) v =
      (Real.cosh v*Real.cos r - Real.cos x)^2 + (Real.sinh v*Real.sin r)^2 := by
  unfold kernelN
  rw [Real.cos_add,Real.cos_sub]
  constructor
  · linear_combination
      (Real.sin x)^2 * Real.cosh_sq_sub_sinh_sq v +
      (-Real.cosh v^2 + Real.cos r^2) * Real.sin_sq_add_cos_sq x -
      Real.sin x^2 * Real.sin_sq_add_cos_sq r
  · linear_combination
      (Real.sin r)^2 * Real.cosh_sq_sub_sinh_sq v +
      (-Real.cosh v^2 + Real.cos x^2) * Real.sin_sq_add_cos_sq r -
      Real.sin r^2 * Real.sin_sq_add_cos_sq x

theorem sh (hv : 0 < v) : v ≤ Real.sinh v := by
  linarith only [Flow.hyper hv.le,pow_nonneg hv.le 3]

theorem prod_min {g : ℝ} (hg : 0 < g) (he : g^2 = kernelN (r+x) v * kernelN (r-x) v) :
    Real.sinh v*Real.sin r ≤ g := by
  rw [(product r x v).2] at he
  nlinarith only [he,hg,sq_nonneg (Real.cosh v*Real.cos r - Real.cos x)]

theorem frac (hr : r ∈ Icc 0 Real.pi) (hv : 0 < v) : curvature r v ≤ 1/v := by
  have h := kernelN_angle_pos hv.ne' r
  rw [curvature,div_le_div_iff₀ h hv,one_mul]
  have he := prod_min (x := 0) h (by rw [add_zero,sub_zero,sq])
  linarith only [he,mul_le_mul_of_nonneg_right (sh hv)
    (Real.sin_nonneg_of_nonneg_of_le_pi hr.1 hr.2)]

theorem scaled_jump (hr : r ∈ Icc 0 Real.pi) (hx : x ∈ Icc 0 Real.pi) (hv : 0 < v) :
    jump r v x ≤ 2*x/v ∧ Real.sinh (jump r v x/2) ≤ x/v := by
  obtain ⟨g,hg,he,hu,hs⟩ := (pair hr hx hv).2
  have h₀ := Real.sin_nonneg_of_nonneg_of_le_pi hr.1 hr.2
  have h : v*Real.sin r ≤ g := (mul_le_mul_of_nonneg_right (sh hv) h₀).trans (prod_min hg he)
  constructor
  · rw [le_div_iff₀ hv]
    apply le_of_mul_le_mul_left _ hg
    linarith only [mul_le_mul_of_nonneg_right hu hv.le,mul_le_mul_of_nonneg_right h hx.1,
      mul_le_mul_of_nonneg_left (sin_up hx.1) (mul_nonneg hv.le h₀)]
  rw [le_div_iff₀ hv]
  apply le_of_mul_le_mul_left _ hg
  linarith only [congrArg (fun z => z*v) hs,mul_le_mul_of_nonneg_right h hx.1,
    mul_le_mul_of_nonneg_left (sin_up hx.1) (mul_nonneg hv.le h₀)]

end
end VortexM2.Edge
