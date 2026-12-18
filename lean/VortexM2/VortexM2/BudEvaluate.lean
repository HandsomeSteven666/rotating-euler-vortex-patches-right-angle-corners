import VortexM2.BudChecks
import VortexM2.BudDouble

open Filter Set
namespace VortexM2.Bud
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

def mapped (m i : ℕ) (x : ℝ) := series (fun j => rotate i j x) 7 (key m)/10^31

theorem substituted (m : ℕ) (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    |mapped m i (position i t)-Sepal.source m (Sepal.zeta i t)| ≤ 1/2^82 := by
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
  have hw : (weight 7 (key m):ℝ) ≤ 4*10^31 := by
    have hg := identities m
    simp only [identity,Bool.and_eq_true,decide_eq_true_eq] at hg
    exact_mod_cast hg.1.2
  have hv := identify (identities m) hz
  rw [raw_source] at hv
  change series (fun j => basis j y) 7 (key m) = _ at hv
  rw [hv,abs_le] at he
  push_cast at he
  change |mapped m i x-Sepal.source m (zCoord i x)| ≤ _
  rw [mapped,abs_le]
  constructor <;> linarith only [hw,he.1,he.2]

theorem diff_ok (i : ℕ) :
    Exact width (difference i) (fun x => 2^121*(2*Sepal.factor-poly (coeff i) x)) := by
  apply ((scalar_ok _ _).plus ((point_ok _).scale (-1))).congr
  intro x
  rw [Sepal.factor]
  push_cast
  ring

theorem normalized_ok (m i : ℕ) :
    Exact width (normalized m i)
      (fun x => (2:ℝ)^(121*8)*10^31*(1-zCoord i x*mapped m i x)) := by
  apply ((scalar_ok _ _).plus (((zl_ok i).times (folded_ok (arg_ok i) 7 (key m))).scale (-1))).congr
  intro x
  rw [mapped,base]
  push_cast
  ring

end
end VortexM2.Bud
