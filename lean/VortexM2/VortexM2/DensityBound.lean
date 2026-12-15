import VortexM2.DensityIdentity

open Set MeasureTheory Filter
namespace VortexM2.Density
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly val mul add sum_val mul_val)
variable {G P : ℝ → ℝ} {Y M : ℝ} {c : List ℚ} {A H : Poly}

theorem estimate (h : valid A H = true) (hP : P = centerPolynomial (decode A))
    (hz : z ∈ Icc (0:ℝ) (1/44)) :
    |mellinF0 P z - short H z| ≤ 1/10^15 := by
  have hi : mass (error A H) ≤ 1000*(den A)^2 := of_decide_eq_true h
  have hj : (mass (error A H):ℝ) ≤ 1000*(den A:ℝ)^2 := by exact_mod_cast hi
  have he := (mass_bound (error A H) (coords hz)).trans hj
  have hd := den_pos A
  have hu : (0:ℝ) < unit := by norm_num [unit]
  rw [error_val A H z P hP,abs_mul,abs_of_pos (by positivity :
    (0:ℝ) < (den A:ℝ)^2 * (unit:ℝ))] at he
  have hs : |(1+(mellinQ P z)^2)*short H z - (P z)^2| ≤ 1/10^15 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (den A:ℝ)^2*(unit:ℝ))
    exact he.trans_eq (by norm_num [unit]; ring)
  have hp : 1 ≤ 1+(mellinQ P z)^2 := le_add_of_nonneg_right (sq_nonneg _)
  have hn := zero_lt_one.trans_le hp
  rw [abs_sub_comm,mellinF0,show short H z - (P z)^2/(1+(mellinQ P z)^2) =
    ((1+(mellinQ P z)^2)*short H z - (P z)^2)/(1+(mellinQ P z)^2) by field_simp;ring,
    abs_div,abs_of_pos hn]
  exact (div_le_self (abs_nonneg _) hp).trans hs

end
end VortexM2.Density
