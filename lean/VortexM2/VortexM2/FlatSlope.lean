import VortexM2.FlatSum
import VortexM2.RatChebMidpoint

open Set MeasureTheory Filter
namespace VortexM2.Flat
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ}

def Lip (P : ℝ → ℝ) := ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1,
  |P y - P x| ≤ 21 * |y-x|

theorem lip2 : Lip P2 := fun _ hx _ hy => newCenterPolynomial_lipschitz hx hy

set_option maxRecDepth 4096 in
theorem cap3 :
    (∑ n ∈ Finset.range 64, |Low.c3.getD n 0| * 2 * (n:ℚ)^2) ≤ 21 := by
  decide +kernel

theorem deriv3 (hx : x ∈ Ioo (0:ℝ) 1) : ‖deriv P3 x‖ ≤ 21 := by
  rw [P3,(centerPolynomial_hasDerivAt _ _).deriv,show Low.c3.length = 64 by decide,Real.norm_eq_abs]
  have hq : |2*x-1| < 1 := abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have ht : (∑ n ∈ Finset.range 64, |(Low.c3.getD n 0:ℝ)| * 2 * (n:ℝ)^2) ≤ 21 :=
    by exact_mod_cast cap3
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun n _ => ?_).trans ht)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [mul_le_mul_of_nonneg_left (chebEval_deriv_abs_le n hq)
    (show 0 ≤ |(Low.c3.getD n 0:ℝ)| * 2 by positivity)]

theorem lip3 : Lip P3 := by
  intro x hx y hy
  simpa only [Real.norm_eq_abs] using
    (convex_Ioo (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (centerPolynomial_hasDerivAt Low.c3 t).differentiableAt)
      (fun _ ht => deriv3 ht) hx hy

end
end VortexM2.Flat
