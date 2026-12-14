import VortexM2.PanelCheck
import VortexM2.WallBounds
import VortexM2.RationalCosTaylor

namespace VortexM2.Flow
open Panels

structure Slot where
  z : ℕ
  p : ℕ
  d : ℕ
  log : ℕ

def frac (n i : ℕ) : ℚ := (i:ℚ)^2 / (n:ℚ)^2
def arg (q : ℚ) := q*(2-q)
def leftZ (j : ℕ) : ℚ := j/10^10
def rightZ (j : ℕ) : ℚ := ((j:ℚ)+1)/10^10
def high (j : ℕ) : ℚ := j/10^6
def angle (u : ℚ) := 314159/100000*u
def baseD (j : ℕ) : ℚ := j/10^16
def liftH (q : ℚ) (j : ℕ) :=
  31416/10000*arg q/2 * high j + min (31416/10000*q/5) (1/5000)
def cosTop (x : ℚ) := cosTaylorRat x 16+2*|x|^16/(Nat.factorial 16 : ℚ)

def zOK (q : ℚ) (j : ℕ) :=
  let a := 1/leftZ j - 1
  let b := 1/rightZ j - 1
  decide (0 < leftZ j ∧ 0 < rightZ j ∧ 0 ≤ a ∧ a < N ∧
    0 ≤ b ∧ b < N ∧ 1 ≤ arg q*lo a ∧ (rightZ j = 1 ∨ arg q*hi b ≤ 1))

def pOK (m : ℕ) (r : Slot) :=
  Wall.test (Wall.mul (-1) (Wall.config m).high) (-(r.p:ℤ)*10^42) (10^10) r.z

def dOK (x : ℚ) (r : Slot) := decide (0 < baseD r.d ∧ baseD r.d ≤ 1-cosTop (angle x))

def topN (d h : ℚ) := (hi h + 1/hi h)/2 - 1 + d
def coeff (h J : ℚ) := h^2/(3*J)+h^4/(30*J)+h^4/(15*J^2)
def score (m : ℕ) (d h u : ℚ) :=
  let b : ℚ := 2/m
  (1-1/hi (b*h))/b + u - (1-1/lo (b*h))*coeff h (topN d h)
def colOK (m : ℕ) (d h u : ℚ) :=
  decide (0 < h ∧ h < N ∧ 0 ≤ (2/m)*h ∧ (2/m)*h < N ∧ 1 ≤ lo ((2/m)*h) ∧
    0 ≤ u ∧ u < N ∧ topN d h ≤ lo u*d)
def ok (m n i : ℕ) (r : Slot) :=
  zOK (frac n (i+1)) r.z && pOK m r && dOK (frac n i) r &&
    colOK m (baseD r.d) (liftH (frac n (i+1)) r.p) (high r.log)

def price (m n i : ℕ) (r : Slot) : ℤ :=
  ⌈score m (baseD r.d) (liftH (frac n (i+1)) r.p) (high r.log)*10^6⌉ * (2*i+1)

def costs (m n : ℕ) : ℕ → List Slot → ℤ
  | _, [] => 0
  | i, r::rs => price m n i r + costs m n (i+1) rs

def valid (m n : ℕ) : ℕ → List Slot → Bool
  | _, [] => true
  | i, r::rs => ok m n i r && valid m n (i+1) rs

structure Chunk where
  count : ℕ
  bill : ℤ
  rows : List Slot

def checked (m n i : ℕ) (c : Chunk) :=
  valid m n i c.rows && decide (c.rows.length = c.count ∧ costs m n i c.rows ≤ c.bill)

def trace (m n : ℕ) : ℕ → (cs : List Chunk) → Prop
  | _, [] => True
  | i, c::cs => checked m n i c = true ∧ trace m n (i+c.count) cs

def totalBill (cs : List Chunk) : ℤ := (cs.map Chunk.bill).sum
def count (cs : List Chunk) : ℕ := (cs.map Chunk.count).sum

def totalOK (n : ℕ) (cs : List Chunk) :=
  decide (1+count cs = n ∧ 3*(8*10^6+totalBill cs) ≤ 4*10^6*(n:ℤ)^2)
end VortexM2.Flow
