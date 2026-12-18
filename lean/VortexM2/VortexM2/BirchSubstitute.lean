import VortexM2.BirchLipschitz
import VortexM2.BirchChecks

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

open Bud (weight series rotate zCoord basis close growth basis_bound perturb)

def mapped (m i : ℕ) (x : ℝ) := series (fun j => rotate i j x) 7 (key m)/(price:ℝ)

theorem substituted (m : ℕ) (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    |mapped m i (position i t)-kernel (Sepal.source m) (Sepal.zeta i t)| ≤ 1/2^82 := by
  let x := position i t
  let y := 2*zCoord i x-1
  have hx := Frond.position_mem ht
  have hz : zCoord i x ∈ Icc (0:ℝ) 1 := Sepal.zeta_mem hi ht
  have hy : y ∈ Icc (-1:ℝ) 1 := by
    unfold y
    constructor <;> linarith only [hz.1,hz.2]
  have hh : ∀ j < 7, |rotate i j x-basis j y| ≤ 1/2^94 :=
    fun j hj => (close hi hx hy hj).trans (growth hj)
  have hb : ∀ j < 7, |basis j y| ≤ 2 := fun j _ => (basis_bound j hy).trans (by norm_num)
  have hr : ∀ j < 7, |rotate i j x| ≤ 2 := by
    intro j hj
    have he := norm_le_norm_add_norm_sub' (rotate i j x) (basis j y)
    simp only [Real.norm_eq_abs] at he
    linarith only [he,hh j hj,basis_bound j hy]
  have he := perturb (by norm_num : (0:ℝ) ≤ 1/2^94) hr hb hh (key m)
  have hw : (weight 7 (key m):ℝ) ≤ 3*price := by exact_mod_cast (valid m).bound
  have hv := (valid m).mapped _ hz
  rw [Bud.raw_source] at hv
  change series (fun j => basis j y) 7 (key m) = _ at hv
  rw [hv,abs_le] at he
  change |mapped m i x-kernel (Sepal.source m) (zCoord i x)| ≤ _
  rw [mapped,div_sub' price_pos.ne',abs_div,abs_of_pos price_pos,div_le_iff₀ price_pos]
  rw [abs_le]
  constructor <;> linarith only [hw,he.1,he.2,price_pos]

theorem component (m : ℕ) (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    |mapped m i (position i t)-kernel (Sepal.source m) (centerZ (Grove.angle t))| ≤ 1/2^80 :=
  (abs_sub_le _ _ _).trans ((add_le_add (substituted m hi ht)
    (replace_coordinate m hi ht)).trans (by norm_num))

theorem kernel_bound (m : ℕ) (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    |kernel (Sepal.source m) (centerZ (Grove.angle t))| ≤ 3 := by
  rw [← Bud.raw_source]
  exact size_kernel (valid m) (Bridge.zmem (Mask.near (Sepal.time_domain hi ht)).domain)

theorem mapped_bound (m : ℕ) (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    |mapped m i (position i t)| ≤ 4 := by
  have he := abs_sub_le (mapped m i (position i t))
    (kernel (Sepal.source m) (centerZ (Grove.angle t))) 0
  rw [sub_zero,sub_zero] at he
  linarith only [he,kernel_bound m hi ht,component m hi ht]

end
end VortexM2.Birch
