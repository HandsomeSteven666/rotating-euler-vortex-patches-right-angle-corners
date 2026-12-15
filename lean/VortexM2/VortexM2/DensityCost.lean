import VortexM2.DensityMass

open Set MeasureTheory Filter
namespace VortexM2.Density
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly val mul add sum_val mul_val)
variable {G P : ℝ → ℝ} {Y M : ℝ} {c : List ℚ} {A H : Poly}

theorem series_cost (A X Y : Poly) {x y : ℤ} (hx : mass X ≤ x) (hy : mass Y ≤ y) :
    mass (series A X Y) ≤ price A x y := by
  induction A generalizing X Y x y with
  | nil => exact le_rfl
  | cons a A ih =>
    have hb : mass (step X Y) ≤ 88*y+1936*x :=
      (mass_step _ _).trans (add_le_add (mul_le_mul_of_nonneg_left hy (by norm_num))
        (mul_le_mul_of_nonneg_left hx (by norm_num)))
    rw [series,price]
    refine (mass_add _ _).trans (add_le_add ?_ (ih _ _ hy hb))
    rw [mass_mul,Int.natCast_natAbs,abs_mul,abs_of_pos
      (by positivity : 0 < (44:ℤ)^(A.length+1))]
    exact mul_le_mul_of_nonneg_left hx (by positivity)

theorem coeff_cost (A : Poly) : mass (coeff A) ≤ price A 1 44 :=
  series_cost _ _ _ (by norm_num [mass]) (by norm_num [mass])

theorem den_i (A : Poly) : 0 < den A := by unfold den base scale; positivity

theorem bottom_cost (A : Poly) : mass (bottom A) ≤ den A + 2*price A 1 44 := by
  unfold bottom
  refine (mass_add _ _).trans ?_
  rw [mass,mass,mass_mul,Int.natCast_natAbs,abs_of_pos (den_i A)]
  norm_num
  have hh := mass_add (coeff A) (0 :: coeff A)
  rw [mass] at hh
  norm_num at hh
  linarith only [hh,coeff_cost A]

theorem product_cost {p q : Poly} {n k : ℤ} (hp : mass p ≤ n) (hq : mass q ≤ k) :
    mass (prod p q) ≤ n*k :=
  (mass_prod _ _).trans (mul_le_mul hp hq (mass_pos _) ((mass_pos _).trans hp))

theorem error_cost (A H : Poly) : mass (error A H) ≤ cost A H := by
  unfold error cost
  dsimp only
  refine (mass_add _ _).trans (add_le_add (product_cost ?_ le_rfl) ?_)
  · refine (mass_add _ _).trans (add_le_add ?_ (product_cost (bottom_cost A) (bottom_cost A)))
    rw [mass,mass,Int.natCast_natAbs,abs_of_nonneg (sq_nonneg _),add_zero]
  · rw [mass_mul,abs_neg,abs_of_pos (by norm_num [unit] : 0 < unit*88^2)]
    exact mul_le_mul_of_nonneg_left (product_cost (coeff_cost A) (coeff_cost A))
      (by norm_num [unit])

end
end VortexM2.Density
