import VortexM2.PineSquare

open Set hiding prod
namespace VortexM2.Pine
noncomputable section
open Sector
open Wall (Poly add mul)
open Density (mass prod)
open Mask (pack)
open Frond (delay bump Circle)
open Cedar (Grid Block row load)
open Sap (terms)
open scoped ComplexConjugate
variable {w k n m i j a b r s u v D E : ℕ} {p q : Poly}
variable {x y : ℝ} {Z W X Y : ℂ}

open Cedar (realPart imagPart squarePart val test)

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 4096
set_option Elab.async false

theorem accepted : check realPart imagPart squarePart = true := by decide +kernel

theorem candidate (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    |val realPart x y^2+val imagPart x y^2-val squarePart x y| ≤ 1/2^76 :=
  checked accepted hx hy

theorem reject_narrow : test 208 224 33525 (2^96)
    (square 224 realPart imagPart squarePart) = false := by decide +kernel

end
end VortexM2.Pine
