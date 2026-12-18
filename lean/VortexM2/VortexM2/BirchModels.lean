import VortexM2.BirchNumeric

open Filter Set
namespace VortexM2.Birch
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Stem (code rate poly evaluated coeff frequency unit)
open Bud (scalar scalar_ok)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

theorem factor_error (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    |factor i t-(1-Grove.angle t/Real.pi)| ≤ 1/2^100 := by
  have hp : |Sepal.factor-Real.pi| ≤ 1/2^120 := Stem.link_pi
  have hh : 3 ≤ Sepal.factor := by linarith only [(abs_le.mp hp).1,Real.pi_gt_d2]
  have hs := (Mask.near (Sepal.time_domain hi ht)).domain
  have hf := Real.pi_pos
  have hu : 0 < Sepal.factor := by linarith only [hh]
  have h₁ : |Grove.angle t| ≤ 4 := by
    rw [abs_of_pos hs.1]
    exact hs.2.trans Real.pi_lt_four.le
  rw [factor,sub_sub_sub_cancel_left,show Grove.angle t/Real.pi-frequency i t/Sepal.factor =
    ((Sepal.factor-Real.pi)*Grove.angle t-Real.pi*(frequency i t-Grove.angle t))/
      (Real.pi*Sepal.factor) by field_simp;ring,abs_div,abs_of_pos
        (by positivity : 0 < Real.pi*Sepal.factor),div_le_iff₀ (by positivity)]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hf]
  have h₂ := mul_le_mul hp h₁ (abs_nonneg _) (by norm_num)
  have h₃ := mul_le_mul Real.pi_lt_four.le (Stem.frequency_bound hi ht)
    (abs_nonneg _) (by norm_num)
  linarith only [h₂,h₃,mul_le_mul Real.pi_gt_three.le hh (by norm_num) hf.le]

theorem unit_factor (hs : s ∈ Ioc 0 Real.pi) : |1-s/Real.pi| ≤ 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one Real.pi_pos).mpr hs.2))]
  exact sub_le_self _ (div_nonneg hs.1.le Real.pi_pos.le)

theorem uniform (hm : m ∈ Icc 2 3) (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    |approx m i t-Maple.slope (Sepal.source m) (Grove.angle t)| ≤ 1/2^79 := by
  have hs := (Mask.near (Sepal.time_domain hi ht)).domain
  refine (abs_sub_le _ _ _).trans ((add_le_add (numeric hm hi ht) le_rfl).trans ?_)
  rw [slope_eq,show ∀ b c x y : ℝ, b*x-c*y = (b-c)*x+c*(x-y) by intros;ring]
  refine (add_le_add le_rfl (abs_add_le _ _)).trans ?_
  rw [abs_mul,abs_mul]
  have he := mul_le_mul (factor_error hi ht) (mapped_bound m hi ht)
    (abs_nonneg _) (by norm_num)
  have hf := mul_le_mul (unit_factor hs) (component m hi ht) (abs_nonneg _) zero_le_one
  exact (add_le_add le_rfl (add_le_add he hf)).trans (by norm_num)

theorem two (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    |approx 2 i t-deriv initialNewtonProfile (Grove.angle t)| ≤ 1/2^79 := by
  have he : Sepal.source 2 = Bridge.P2 := by
    change Hol.source Density.a2 = _
    rw [Hol.source,Density.original2]
  rw [(Maple.slope2 (Mask.near (Sepal.time_domain hi ht)).domain).deriv,← he]
  exact uniform ⟨le_rfl,by decide⟩ hi ht

theorem three (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    |approx 3 i t-deriv Solo.F (Grove.angle t)| ≤ 1/2^79 := by
  have he : Sepal.source 3 = Bridge.P3 := by
    change Hol.source Density.a3 = _
    rw [Hol.source,Density.original3]
  rw [(Maple.slope3 (Mask.near (Sepal.time_domain hi ht)).domain).deriv,← he]
  exact uniform ⟨by decide,le_rfl⟩ hi ht

end
end VortexM2.Birch
