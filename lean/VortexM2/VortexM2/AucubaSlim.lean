import VortexM2.AucubaLimits

open Set hiding prod
namespace VortexM2.Aucuba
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

namespace Compact

open Ginkgo (Pair Tile Rows entry gradient depth unpack fits weight velocity nonzero nPart mPart)
open Tamarix (masks panels approx)
def bits (_ : ℕ) := 232
def width (_ : ℕ) := 149
def slots (j : ℕ) := width j*271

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

def one (j : ℕ) (p : Cassis.Input) (l : ℕ) := matrix j false (Linden.rows p l)
def input (j : ℕ) (p : Cassis.Pair) (l : Linden.Width) : Code j :=
  ⟨one j p.r l.r,one j p.i l.i⟩

def tiny (q : ℕ) (z : Code j) := Cedar.test (bits j) (width j) (slots j) (2^q) z.r &&
  Cedar.test (bits j) (width j) (slots j) (2^q) z.i

def linkN (m j : ℕ) (z a : Tile) :=
  ((input 8 (panels m j).g (masks m j).g).times (packed 8 z.d)).sub ((packed 8 a.d).lift 112)
def linkM (m j : ℕ) (z a : Tile) :=
  let v := panels m j
  let diff := ((rate 8 z.d).scale 32).sub ((packed 8 z.d).scale (if j = 7 then Ginkgo.weight j else 0))
  let sub := (((input 8 v.u (masks m j).u).rot.times (packed 8 z.d)).sub ((packed 8 a.h).lift 112))
  (((input 8 v.v (masks m j).v).times diff).plus (sub.scale (Ginkgo.weight j)))

end Compact

end
end VortexM2.Aucuba
