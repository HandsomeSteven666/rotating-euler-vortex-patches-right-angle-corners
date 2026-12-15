import VortexM2.AtlasEncode

open Set MeasureTheory Filter
namespace VortexM2.Atlas
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly val add mul mul_val sum_val)
open Density (mass pack mass_add mass_mul mass_pos pack_add pack_mul decode)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ} {i j k : ℕ}

theorem next_price (hi : i ≤ 16) (X Y : Poly) :
    mass (next i X Y) ≤ 102*mass Y + 2304*mass X := by
  unfold next
  refine ((mass_add _ _).trans (add_le_add (mass_add _ _) le_rfl)).trans ?_
  rw [mass_mul,mass_mul,mass,mass_mul,abs_mul,abs_mul,abs_of_pos (radius_pos i)]
  norm_num
  linarith only [mul_le_mul_of_nonneg_right (offset_bound hi) (mass_pos Y),
    mul_le_mul_of_nonneg_right (radius_le i) (mass_pos Y)]

theorem series_price (hi : i ≤ 16) (A X Y : Poly) {x y : ℤ} (hx : mass X ≤ x) (hy : mass Y ≤ y) :
    mass (series i A X Y) ≤ price A x y := by
  induction A generalizing X Y x y with
  | nil => exact le_rfl
  | cons a A ih =>
    have hb := (next_price hi X Y).trans (add_le_add
      (mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℤ) ≤ 102))
      (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℤ) ≤ 2304)))
    rw [series,price]
    refine (mass_add _ _).trans (add_le_add ?_ (ih _ _ hy hb))
    rw [mass_mul,Int.natCast_natAbs,abs_mul,abs_of_pos
      (by positivity : 0 < (48:ℤ)^(A.length+1))]
    exact mul_le_mul_of_nonneg_left hx (by positivity)

theorem vector_cost (hi : i ≤ 16) (A : Poly) : mass (vector A i) ≤ cost A := by
  have hh : mass [offset i,radius i] ≤ 51 := by
    rw [mass,mass,mass,Int.natCast_natAbs,Int.natCast_natAbs,abs_of_pos (radius_pos i)]
    linarith only [offset_bound hi,radius_le i]
  have he : mass (coeff A i) ≤ price A 1 51 := series_price hi _ _ _ (by norm_num [mass]) hh
  have hp := mass_pos (coeff A i)
  unfold vector cost
  refine ((mass_add _ _).trans (add_le_add le_rfl (mass_add _ _))).trans ?_
  rw [mass_mul,mass,mass,mass,mass_mul,Int.natCast_natAbs,abs_neg,abs_neg,
    abs_of_pos (radius_pos i),abs_of_nonneg (center_bound hi).1,
    abs_of_pos (mul_pos (by norm_num) (base_pos A))]
  norm_num
  linarith only [he,mul_le_mul_of_nonneg_right (center_bound hi).2 hp,
    mul_le_mul_of_nonneg_right (radius_le i) hp]

end
end VortexM2.Atlas
