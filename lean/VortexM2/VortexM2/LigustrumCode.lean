import VortexM2.LigustrumTiles2
import VortexM2.LigustrumTiles3

open Set hiding prod
namespace VortexM2.Ligustrum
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

open Ginkgo (Pair Tile Rows entry gradient depth unpack fits weight velocity nonzero nPart mPart)
open Myrica (masks panels approx)
def bits (j : ℕ) := if j < 8 then 232 else 352
def width : ℕ → ℕ
  | 0 => 151
  | 1 => 159
  | 2 => 163
  | 3 => 147
  | 4 => 125
  | 5 => 135
  | 6 => 131
  | 7 => 153
  | 8 => 247
  | 9 => 237
  | 10 => 223
  | 11 => 193
  | 12 => 169
  | 13 => 177
  | 14 => 173
  | _ => 269
def height : ℕ → ℕ
  | 0 => 133
  | 1 => 145
  | 2 => 159
  | 3 => 173
  | 4 => 179
  | 5 => 213
  | 6 => 267
  | 7 => 273
  | 8 => 199
  | 9 => 199
  | 10 => 199
  | 11 => 199
  | 12 => 199
  | 13 => 215
  | 14 => 271
  | _ => 269
def slots (j : ℕ) := width j*height j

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
  ((input j (panels m j).g (masks m j).g).times (packed j z.d)).sub ((packed j a.d).lift 112)
def linkM (m j : ℕ) (z a : Tile) :=
  let v := panels m j
  let diff := ((rate j z.d).scale 32).sub ((packed j z.d).scale (if j = 7 then Ginkgo.weight j else 0))
  let sub := (((input j v.u (masks m j).u).rot.times (packed j z.d)).sub ((packed j a.h).lift 112))
  (((input j v.v (masks m j).v).times diff).plus (sub.scale (Ginkgo.weight j)))


open Ginkgo (digits smooth tail)
def two (j : ℕ) : Code j := ⟨Cedar.scalar (2^113),Cedar.scalar 0⟩

def realOnly (j : ℕ) (p : Cassis.Input) (l : ℕ) : Code j := ⟨one j p l,Cedar.scalar 0⟩

def offset (j w : ℕ) :=
  Cedar.vertical (Ginkgo.column (bits j*width j) 49 (Myrica.row w))

def tol (j : ℕ) := if j < 5 then 251 else if j < 7 then 248 else 246

def angle (m j : ℕ) := offset j (Myrica.column m).e
def fixed (m j : ℕ) (p : Bool) : Code j :=
  ⟨(offset j (Myrica.column m).r).scale (-1),
    (offset j (Myrica.column m).i).scale (if p then -1 else 1)⟩

def idx (j : ℕ) := j+8
def growth (j : ℕ) :=
  Cedar.horizontal (Frond.cheb (bits (idx j)) ((digits j).length-1) (digits j))
def xp (j : ℕ) := if j = 7 then Cedar.scalar (2^121) else growth j
def yp (m j : ℕ) (p : Bool) : Code (idx j) :=
  if j = 7 then
    (fixed m (idx j) p).real (Cedar.horizontal (Frond.cheb (bits (idx j)) ((digits j).length-1) (digits j)))
  else (fixed m (idx j) p).lift 121
def vpart (m j : ℕ) := (input (idx j) (panels m j).v (masks m j).v).real (xp j)
def basis (m j : ℕ) (p : Bool) := (yp m j p).lift 1
def mixed (m j : ℕ) (p : Bool) := (vpart m j).plus (basis m j p)

def origin (m j : ℕ) (p : Bool) :=
  (((two (idx j)).plus (input (idx j) (panels m j).u (masks m j).u)).lift 110).sub
    ((fixed m (idx j) p).real (angle m (idx j)))
def middle (m j : ℕ) (p : Bool) (a : Tile) :=
  let b := ((vpart m j).scale 3).plus (basis m j p)
  (((origin m j p).lift 107).plus (b.times (packed (idx j) a.d))).sub
    ((mixed m j p).times (packed (idx j) a.h))

def base (m j : ℕ) := (two (idx j)).plus (input (idx j) (panels m j).u (masks m j).u)
def lower (m j : ℕ) (p : Bool) (z a : Tile) :=
  let d := idx j
  let r := ((base m j).lift 217).plus ((mixed m j p).times (packed d a.d))
  let h := packed d z.h
  let s := panels m j
  let c := ((h.scale (Ginkgo.weight j)).plus ((rate d z.h).scale 32)).lift 112
  let last := c.plus (((realOnly d s.e (masks m j).e).rot.times h).scale (Ginkgo.weight j))
  (r.scale (Ginkgo.weight j)).sub (last.lift 121)

def limitM (j : ℕ) := if j = 0 then 122 else 121

def fast (m j : ℕ) (p : Bool) (z a : Tile) :=
  tiny 117 (linkN m j z a) && tiny (limitM j) (linkM m j z a) &&
  tiny (tol j) (middle m j p a) && tiny 254 (lower m j p z a)

end
end VortexM2.Ligustrum
