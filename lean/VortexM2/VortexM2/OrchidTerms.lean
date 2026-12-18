import VortexM2.OrchidPowers

open Filter Set
namespace VortexM2.Orchid
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Calyx (Chart bit row image entry rateC arg Align In)
open Frond (Pair)
open Bud (scalar scalar_ok)
open Graded (place table codes edge)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

theorem coeff_a (m : ℕ) (hn : n < 10) :
    (coeffA m n:ℝ)*(B0:ℝ)^(n+2)*U0 =
      (denominator m:ℝ)*(9216/((n+1:ℝ)*(n+2:ℝ))) := by
  have he : (B0:ℝ)^(10-n)*(B0:ℝ)^(n+2) = (B0:ℝ)^12 := by
    rw [← pow_add,show 10-n+(n+2)=12 by omega]
  rw [coeffA,denominator]
  push_cast
  rw [(factor hn).1,← he]
  ring

theorem coeff_b (hm : m ∈ Icc 2 3) (hn : n < 10) :
    (coeffB n:ℝ)*(B0:ℝ)^(n+1+2)*U0*U0 =
      (denominator m:ℝ)*(2304/(m:ℝ)/((n+1:ℝ)*(n+3:ℝ))) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by have := hm.1;omega)
  have he : (B0:ℝ)^(9-n)*(B0:ℝ)^(n+1+2) = (B0:ℝ)^12 := by
    rw [← pow_add,show 9-n+(n+1+2)=12 by omega]
  rw [coeffB,denominator]
  push_cast
  rw [(factor hn).2,← he]
  field_simp
  ring

def weight (m : ℕ) (q : Bank) (x : ℝ) (n : ℕ) :=
  Pollen.weight (rotation q x) (BoundaryLog.width m (image q.freq x)) n

theorem term_ok (hm : m ∈ Icc 2 3) (q : Bank) (hn : n < 10) :
    Exact stride (term m q n) (fun x => (denominator m:ℝ)*(weight m q x n*modes q x n)) := by
  apply ((((real_power q n).scale _).plus (((real_power q (n+1)).times
    (column_ok q.freq)).scale _)).times (column_ok _)).congr
  intro x
  rw [modes,weight,Pollen.weight,BoundaryLog.width]
  linear_combination (norm := ring)
    Pollen.power (rotation q x) n*image (q.modes.getD n 0) x * coeff_a m hn +
    Pollen.power (rotation q x) (n+1)*image q.freq x*image (q.modes.getD n 0) x * coeff_b hm hn

end
end VortexM2.Orchid
