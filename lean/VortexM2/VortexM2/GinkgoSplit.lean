import VortexM2.GinkgoPass

open Set hiding prod
namespace VortexM2.Ginkgo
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

def linkN (m j : ℕ) (z a : Tile) :=
  ((input 8 (Myrtle.data m j).g).times (packed 8 z.d)).sub ((packed 8 a.d).lift 112)
def linkM (m j : ℕ) (z a : Tile) :=
  let v := Myrtle.data m j
  let diff := ((rate 8 z.d).scale 32).sub ((packed 8 z.d).scale (if j = 7 then weight j else 0))
  let sub := (((input 8 v.u).rot.times (packed 8 z.d)).sub ((packed 8 a.h).lift 112))
  (((input 8 v.v).times diff).plus (sub.scale (weight j)))

def idx (j : ℕ) := if j = 7 then 8 else j
def xp (j : ℕ) := if j = 7 then Cedar.scalar (2^121) else growth j
def yp (m j : ℕ) (p : Bool) : Code (idx j) :=
  if j = 7 then
    (fixed m (idx j) p).real (Cedar.horizontal (Frond.cheb (bits (idx j)) ((digits j).length-1) (digits j)))
  else (fixed m (idx j) p).lift 121
def vpart (m j : ℕ) := (input (idx j) (Myrtle.data m j).v).real (xp j)
def basis (m j : ℕ) (p : Bool) := (yp m j p).lift 1
def mixed (m j : ℕ) (p : Bool) := (vpart m j).plus (basis m j p)

def origin (m j : ℕ) (p : Bool) :=
  (((two (idx j)).plus (input (idx j) (Myrtle.data m j).u)).lift 110).sub
    ((fixed m (idx j) p).real (angle m (idx j)))
def middle (m j : ℕ) (p : Bool) (a : Tile) :=
  let b := ((vpart m j).scale 3).plus (basis m j p)
  (((origin m j p).lift 107).plus (b.times (packed (idx j) a.d))).sub
    ((mixed m j p).times (packed (idx j) a.h))

def base (m j : ℕ) := (two (idx j)).plus (input (idx j) (Myrtle.data m j).u)
def lower (m j : ℕ) (p : Bool) (z a : Tile) :=
  let d := idx j
  let r := ((base m j).lift 217).plus ((mixed m j p).times (packed d a.d))
  let h := packed d z.h
  let s := Myrtle.data m j
  let c := ((h.scale (weight j)).plus ((rate d z.h).scale 32)).lift 112
  let last := c.plus (((realOnly d s.e).rot.times h).scale (weight j))
  (r.scale (weight j)).sub (last.lift 121)

def tiny (q : ℕ) (z : Code j) := Cedar.test (bits j) (width j) (slots j) (2^q) z.r &&
  Cedar.test (bits j) (width j) (slots j) (2^q) z.i

def tol (j : ℕ) := if j < 5 then 251 else if j < 7 then 248 else 245
def fast (m j : ℕ) (p : Bool) (z a : Tile) :=
  tiny 117 (linkN m j z a) && tiny 121 (linkM m j z a) &&
  tiny (tol j) (middle m j p a) && tiny 254 (lower m j p z a)

end
end VortexM2.Ginkgo
