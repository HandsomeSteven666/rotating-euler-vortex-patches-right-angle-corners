import VortexM2.BirchSubstitute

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

open Bud (width point point_ok base arg arg_ok folded_ok)

def factor (i : ℕ) (t : ℝ) := 1-frequency i t/Sepal.factor

theorem difference_ok (i : ℕ) :
    Exact width (difference i) (fun x => 2^121*(Sepal.factor-poly (coeff i) x)) := by
  apply ((scalar_ok _ _).plus ((point_ok _).scale (-1))).congr
  intro x
  rw [Sepal.factor]
  push_cast
  ring

set_option exponentiation.threshold 2048
set_option maxHeartbeats 1000000

theorem residue_ok (m i : ℕ) : Exact width (residue m i) (fun x =>
    (2:ℝ)^968*price*(Sepal.factor*poly (word m i) x-
      (Sepal.factor-poly (coeff i) x)*mapped m i x)) := by
  apply (((point_ok _).scale _).plus (((difference_ok i).times
    (folded_ok (arg_ok i) 7 (key m))).scale (-1))).congr
  intro x
  rw [mapped,Sepal.factor,base,price]
  push_cast
  ring

theorem numeric (hm : m ∈ Icc 2 3) (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    |approx m i t-factor i t*mapped m i (position i t)| ≤ 1/2^82 := by
  have he := (residue_ok m i).bound (tested hm hi) (Frond.position_mem ht)
  have hp : |Sepal.factor-Real.pi| ≤ 1/2^120 := Stem.link_pi
  have hh : 3 ≤ Sepal.factor := by linarith only [(abs_le.mp hp).1,Real.pi_gt_d2]
  have hu : 0 < Sepal.factor := by linarith only [hh]
  have hx : Sepal.factor*poly (word m i) (position i t)-
      (Sepal.factor-poly (coeff i) (position i t))*mapped m i (position i t) =
      Sepal.factor*(approx m i t-factor i t*mapped m i (position i t)) := by
    unfold approx factor frequency evaluated
    field_simp
    ring
  rw [hx,abs_mul,abs_of_pos (mul_pos (by norm_num : (0:ℝ) < 2^968) price_pos),
    abs_mul,abs_of_pos hu,price] at he
  push_cast at he
  have hl := mul_le_mul_of_nonneg_right hh
    (abs_nonneg (approx m i t-factor i t*mapped m i (position i t)))
  linarith only [he,hl]

end
end VortexM2.Birch
