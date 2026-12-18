import VortexM2.RowanSurface

open Set hiding prod
namespace VortexM2.Rowan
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

open Alder (value drift diagonal diagonal_ok grad grad_eq drift_ok transport project project_range)
open Hazel (Code Tile bits width packed rate fixed twice)

def input (p : Input) := Pine.grid bits width 15 36 false p.data
def vec (m : ℕ) : Code := ⟨input (realAt m),input (imagAt m)⟩
def slope (m : ℕ) : Code := ⟨input (g m),Cedar.scalar (2^112)⟩
def decay : Block := Cedar.horizontal (Frond.cheb bits 28 (Graded.unpack 29 digits))

def first (m : ℕ) (p : Bool) (t : Tile) :=
  let V := vec m
  let B := V.scale (2^121)
  let A := B.plus ((fixed m p).real decay)
  let S := (B.scale 2).plus A
  let L := (slope m).times (packed t.d)
  let K := V.times (((rate t.d).scale 8).plus ((packed t.d).scale (-21)))
  ((twice.plus (S.times L)).scale 21).plus ((A.times K).scale (-1))

def second (m : ℕ) (p : Bool) (t : Tile) :=
  let B := (vec m).scale (2^121)
  let A := B.plus ((fixed m p).real decay)
  let L := (slope m).times (packed t.d)
  let H := ((packed t.h).scale 21).plus ((rate t.h).scale 8)
  ((twice.plus (A.times L)).scale 21).plus (H.scale (-(2^345)))

def testCode (h : Block) := Cedar.test bits width 36157 (2^369) h
def check (z : Code) := testCode z.r && testCode z.i

end
end VortexM2.Rowan
