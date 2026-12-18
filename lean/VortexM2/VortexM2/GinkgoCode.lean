import VortexM2.GinkgoColumn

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

open Laurel (band)
abbrev Rows := List ℕ
structure Pair where
  r : Rows
  i : Rows
structure Tile where
  d : Pair
  h : Pair

def bits (j : ℕ) := if j = 7 then 464 else 352
def width : ℕ → ℕ
  | 0 => 241
  | 1 => 219
  | 2 => 203
  | 3 => 181
  | 4 => 147
  | 5 => 147
  | 6 => 137
  | _ => 171

def slots (j : ℕ) := width j*243
def score (j : ℕ) := if j = 7 then 440 else 329
def bumpSize (j : ℕ) := if j = 7 then 232 else 121
def threshold : ℕ → ℕ
  | 0 => 259
  | 1 => 258
  | 2 => 257
  | 3 => 255
  | 4 => 255
  | 5 => 252
  | 6 => 252
  | _ => 361

def weight (j : ℕ) := (band j).span
def unpack (p : Rows) : Grid := p.map (Graded.unpack 52)
def depth : Grid → ℕ
  | [] => 0
  | a::p => max (a.length-1) (depth p)
def matrix (j : ℕ) (d : Bool) (g : Grid) :=
  Pine.grid (bits j) (width j) (depth g) (g.length-1) d g
def cell (j : ℕ) (d : Bool) (p : Rows) := matrix j d (unpack p)

structure Code (j : ℕ) where
  r : Block
  i : Block

def Code.plus (s t : Code j) : Code j :=
  ⟨Block.plus (bits j) (width j) s.r t.r,Block.plus (bits j) (width j) s.i t.i⟩
def Code.scale (s : Code j) (l : ℤ) : Code j :=
  ⟨s.r.scale l,s.i.scale l⟩
def Code.times (s t : Code j) : Code j :=
  ⟨Block.plus (bits j) (width j) (s.r.times t.r) ((s.i.times t.i).scale (-1)),
   Block.plus (bits j) (width j) (s.r.times t.i) (s.i.times t.r)⟩
def Code.real (s : Code j) (p : Block) : Code j := ⟨p.times s.r,p.times s.i⟩

def Code.neg (s : Code j) := s.scale (-1)
def Code.sub (s t : Code j) := s.plus t.neg
def Code.lift (s : Code j) (n : ℕ) := s.scale (2^n)
def Code.rot (s : Code j) : Code j := ⟨s.i.scale (-2),s.r.scale 2⟩

def packed (j : ℕ) (p : Pair) : Code j := ⟨cell j false p.r,cell j false p.i⟩
def rate (j : ℕ) (p : Pair) : Code j := ⟨cell j true p.r,cell j true p.i⟩

def one (j : ℕ) (p : Myrtle.Input) := matrix j false p.data
def input (j : ℕ) (p : Myrtle.Pair) : Code j := ⟨one j p.r,one j p.i⟩
def realOnly (j : ℕ) (p : Myrtle.Input) : Code j := ⟨one j p,Cedar.scalar 0⟩

def offset (j w : ℕ) :=
  Cedar.vertical (column (bits j*width j) 41 (Laurel.row w))
def angle (m j : ℕ) := offset j (Laurel.column m).e
def fixed (m j : ℕ) (p : Bool) : Code j :=
  ⟨(offset j (Laurel.column m).r).scale (-1),
    (offset j (Laurel.column m).i).scale (if p then -1 else 1)⟩
def digits (j : ℕ) := Frond.lift (band j).digits
def growth (j : ℕ) :=
  Cedar.horizontal (Frond.cheb (bits j) ((digits j).length-1) (digits j))
def axis (j : ℕ) :=
  if j = 7 then Cedar.scalar (2^232) else growth j
def shift (m j : ℕ) (p : Bool) :=
  if j = 7 then (fixed m j p).real (growth j) else (fixed m j p).lift 10

def two (j : ℕ) : Code j := ⟨Cedar.scalar (2^113),Cedar.scalar 0⟩
def test (j : ℕ) (b : Block) := Cedar.test (bits j) (width j) (slots j) (2^threshold j) b
def check (z : Code j) := test j z.r && test j z.i

def secondTest (j : ℕ) (b : Block) :=
  Cedar.test (bits j) (width j) (slots j) (2^(score j-75)) b
def secondCheck (z : Code j) := secondTest j z.r && secondTest j z.i

end
end VortexM2.Ginkgo
