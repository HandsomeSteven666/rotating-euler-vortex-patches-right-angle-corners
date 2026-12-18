import VortexM2.FlaxReduce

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

abbrev Rows := List ℕ
structure Pair where
  r : Rows
  i : Rows
structure Tile where
  d : Pair
  h : Pair

def bits := 464
def width := 299
def unpack (p : Rows) : Grid := p.map (Graded.unpack 52)
def cell (d : Bool) (p : Rows) := Pine.grid bits width 51 32 d (unpack p)

structure Code where
  r : Block
  i : Block

def Code.plus (s t : Code) : Code :=
  ⟨Block.plus bits width s.r t.r,Block.plus bits width s.i t.i⟩
def Code.scale (s : Code) (l : ℤ) : Code :=
  ⟨s.r.scale l,s.i.scale l⟩
def Code.times (s t : Code) : Code :=
  ⟨Block.plus bits width (s.r.times t.r) ((s.i.times t.i).scale (-1)),
   Block.plus bits width (s.r.times t.i) (s.i.times t.r)⟩
def Code.real (s : Code) (p : Block) : Code := ⟨p.times s.r,p.times s.i⟩

def twice : Code := ⟨Cedar.scalar (2^442),Cedar.scalar 0⟩
def packed (p : Pair) : Code := ⟨cell false p.r,cell false p.i⟩
def rate (p : Pair) : Code := Code.scale ⟨cell true p.r,cell true p.i⟩ 2

def input (p : Flax.Input) := Pine.grid bits width 25 36 false p.data
def offset (p : Alder.Input) :=
  Pine.grid bits width 0 36 false ((Willow.edge false p.data).map (fun a => [a]))

def vector (m j : ℕ) : Code :=
  ⟨(input (Flax.height m j)).scale (-1),Cedar.scalar (-(2^112))⟩
def slope (m j : ℕ) : Code :=
  ⟨input (Flax.gradient m j),Cedar.scalar (2^112)⟩
def fixed (m : ℕ) (p : Bool) : Code :=
  ⟨(offset (Alder.realAt m)).scale (-1),(offset (Alder.imagAt m)).scale (if p then -1 else 1)⟩
def growth (j : ℕ) : Block :=
  Cedar.horizontal (Frond.cheb bits 48 (Graded.unpack 49 (Flax.band j).digits))

def first (m j : ℕ) (p : Bool) (t : Tile) :=
  let V := vector m j
  let B := V.real (growth j)
  let A := B.plus ((fixed m p).scale (2^121))
  let S := (B.scale 2).plus A
  let L := (slope m j).times (packed t.d)
  let K := V.times (rate t.d)
  ((twice.plus (S.times L)).scale (Flax.band j).span).plus ((A.times K).scale (-16))

def second (m j : ℕ) (p : Bool) (t : Tile) :=
  let B := (vector m j).real (growth j)
  let A := B.plus ((fixed m p).scale (2^121))
  let L := (slope m j).times (packed t.d)
  let H := ((packed t.h).scale (Flax.band j).span).plus ((rate t.h).scale 16)
  ((twice.plus (A.times L)).scale (Flax.band j).span).plus (H.scale (-(2^345)))

def test (b : Block) := Cedar.test bits width 62491 (2^367) b
def check (z : Code) := test z.r && test z.i

end
end VortexM2.Reed
