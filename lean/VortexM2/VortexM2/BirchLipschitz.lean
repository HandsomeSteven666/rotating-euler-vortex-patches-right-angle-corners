import VortexM2.BirchCodes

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

variable {H p₀ : Poly}

theorem absolute {b : Block} (hb : Exact k b F) (hx : x ∈ Icc (-1:ℝ) 1) :
    |F x| ≤ (b.cost:ℝ) := by
  obtain ⟨p,_,hm,hv⟩ := hb
  obtain ⟨z,hz⟩ := Frond.circle hx
  have he := Frond.value_bound p hz.norm
  rw [hv x z hz,norm_mul,norm_pow,hz.norm,one_pow,one_mul,Complex.norm_real,
    Real.norm_eq_abs] at he
  exact he.trans (by exact_mod_cast hm)

theorem lipschitz (ha : Model A H p₀) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |kernel (Hol.source A) x-kernel (Hol.source A) y| ≤ 16*|x-y| := by
  have hd := Frond.exact_deriv (by decide : 0 < field) (D:=127) ha.size
  have hv (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      ‖(terms 0 H).derivative.eval t‖ ≤ 8*(price:ℝ) := by
    rw [Real.norm_eq_abs]
    exact (absolute hd ht).trans (by
      change (Frond.gradCost 0 H:ℝ) ≤ _
      exact_mod_cast ha.cost)
  have he := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => ((terms 0 H).hasDerivAt t).hasDerivWithinAt) hv (inner hy) (inner hx)
  simp only [Real.norm_eq_abs,ha.original _ hx,ha.original _ hy,← mul_sub,
    sub_sub_sub_cancel_right] at he
  rw [abs_mul,abs_of_pos price_pos,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
  apply le_of_mul_le_mul_left _ price_pos
  linarith only [he]

theorem replace_coordinate (m : ℕ) (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    |kernel (Sepal.source m) (Sepal.zeta i t)-
      kernel (Sepal.source m) (centerZ (Grove.angle t))| ≤ 1/2^81 := by
  have hu := Bridge.zmem (Mask.near (Sepal.time_domain hi ht)).domain
  rw [← Bud.raw_source]
  exact (lipschitz (valid m) (Sepal.zeta_mem hi ht) hu).trans
    ((mul_le_mul_of_nonneg_left (Pollen.coordinates hi ht) (by norm_num)).trans (by norm_num))

end
end VortexM2.Birch
