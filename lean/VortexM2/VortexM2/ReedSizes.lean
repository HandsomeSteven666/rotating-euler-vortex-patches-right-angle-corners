import VortexM2.ReedCode

open Set hiding prod
namespace VortexM2.Reed
noncomputable section
open Sector
open Wall (Poly add mul)
open Density (mass prod)
open Mask (pack)
open Frond (delay bump Circle)
open Cedar (Grid Block row load Exact shape sheet select)
open Sap (terms)
open scoped ComplexConjugate
variable {w k n m i j a b r s u v D E : ℕ} {p q : Poly}
variable {x y t a₀ b₀ h l ε δ : ℝ} {v₀ : Grid} {Z W X Y : ℂ}

def sized (M : ℕ) (p : Rows) := decide (p.length ≤ 33) &&
  decide ((cell false p).cost ≤ (M:ℤ)*2^96) && decide ((cell true p).cost ≤ 2^98)

def valid (M : ℕ) (p : Pair) := sized M p.r && sized M p.i

def bounded (v : Tile) := valid 4 v.d && valid 2 v.h

end
end VortexM2.Reed
