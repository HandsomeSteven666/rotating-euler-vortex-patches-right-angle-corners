import VortexM2.PoleCost
import VortexM2.SharpCost

open Set MeasureTheory Filter
namespace VortexM2.Pole
open Sector Low Ceiling
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

theorem cost_int :
    IntervalIntegrable cost volume 0 1 ∧
    (∫ x in (0:ℝ)..1, cost x) = 135863/60000 := by
  have h₀ : Continuous centerCost := by unfold centerCost; fun_prop
  have h₁ : Continuous rimCost := by unfold rimCost; fun_prop
  have i := h₀.intervalIntegrable (μ := volume) 0 (1/2)
  have j := h₁.intervalIntegrable (μ := volume) (1/2) 1
  obtain ⟨ia,ha⟩ := Sharp.replace (by norm_num) i (g := cost) (fun _ hx => if_pos hx.2)
  obtain ⟨ib,hb⟩ := Sharp.replace (by norm_num) j (g := cost) (fun _ hx => if_neg hx.1.not_le)
  have da (x : ℝ) : HasDerivAt (fun x => (0) + (1846/1000)*x^1 + (0)*x^2 + (107/300)*x^3 + (0)*x^4 + (19/500)*x^5) (centerCost x) x := by
    convert ((((((hasDerivAt_const x (0:ℝ)).add ((hasDerivAt_pow 1 x).const_mul (1846/1000:ℝ))).add ((hasDerivAt_pow 2 x).const_mul (0:ℝ))).add ((hasDerivAt_pow 3 x).const_mul (107/300:ℝ))).add ((hasDerivAt_pow 4 x).const_mul (0:ℝ))).add ((hasDerivAt_pow 5 x).const_mul (19/500:ℝ))) using 1
    norm_num [centerCost]
    ring
  have db (x : ℝ) : HasDerivAt (fun x => (0) + (927/1000)*x^1 + (5747/2000)*x^2 + (-12357/3000)*x^3 + (14062/4000)*x^4 + (-5237/5000)*x^5) (rimCost x) x := by
    convert ((((((hasDerivAt_const x (0:ℝ)).add ((hasDerivAt_pow 1 x).const_mul (927/1000:ℝ))).add ((hasDerivAt_pow 2 x).const_mul (5747/2000:ℝ))).add ((hasDerivAt_pow 3 x).const_mul (-12357/3000:ℝ))).add ((hasDerivAt_pow 4 x).const_mul (14062/4000:ℝ))).add ((hasDerivAt_pow 5 x).const_mul (-5237/5000:ℝ))) using 1
    norm_num [rimCost]
    ring
  refine ⟨ia.trans ib,?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals ia ib,ha,hb,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => da x) i,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => db x) j]
  norm_num

theorem cost_coord :
    Integrable (fun s => cost (coord s)) phaseMeasure ∧
    (∫ s, cost (coord s) ∂phaseMeasure) = Real.pi * (135863/60000) := by
  have i := (cost_int.1.comp_sub_left 1).symm
  rw [sub_self,sub_zero] at i
  have j := i.comp_mul_right Real.pi⁻¹
  rw [zero_div,one_div,inv_inv] at j
  refine ⟨?_,?_⟩
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp
    simpa only [coord,div_eq_mul_inv] using j
  rw [phaseMeasure,← intervalIntegral.integral_of_le Real.pi_pos.le]
  simp only [coord,div_eq_mul_inv]
  rw [intervalIntegral.integral_comp_mul_right (fun x => cost (1-x))
    (inv_ne_zero Real.pi_ne_zero),zero_mul,mul_inv_cancel₀ Real.pi_ne_zero,inv_inv,smul_eq_mul,
    intervalIntegral.integral_comp_sub_left,sub_self,sub_zero,cost_int.2,div_eq_mul_inv]

#print axioms cost_coord

end
end VortexM2.Pole
