import VortexM2.FrondDerivative

open Filter
namespace VortexM2.Frond
noncomputable section
open Sector
open Wall (Poly add mul)
open Density (prod mass mass_pos)
open Disk (value)
open Mask (pack radix)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

def field := 1024
def scale : ℤ := 2^87
def lift (w : ℕ) := Graded.unpack 65 w
def component (w : ℕ) := cheb field 64 (lift w)

structure Pair where
  re : Block
  im : Block

def pairOf (a b : ℕ) : Pair := ⟨component a,component b⟩

def Pair.times (a b : Pair) : Pair :=
  ⟨Block.plus field (a.re.times b.re) ((a.im.times b.im).scale (-1)),
   Block.plus field (a.re.times b.im) (a.im.times b.re)⟩

structure Branch where
  center : Pair
  pole : Pair

def read (p : List ℕ) (j : ℕ) : Branch :=
  ⟨pairOf (p.getD (4*j) 0) (p.getD (4*j+1) 0),
   pairOf (p.getD (4*j+2) 0) (p.getD (4*j+3) 0)⟩

def Branch.mode (b : Branch) : ℕ → Pair
  | 0 => b.center.times b.pole
  | n+1 => (b.mode n).times b.pole

def collect (p : List ℕ) (n : ℕ) : ℕ → Block
  | 0 => ⟨0,0,0⟩
  | j+1 => Block.plus field (collect p n j) (((read p j).mode n).re)

def speed (i : ℕ) : ℤ := 256 / 2^(i-1)

def left (m n i : ℕ) : Block :=
  let p := Sap.coeffs m n i
  Block.plus field ((derivBlock field 64 p).scale (speed i))
    ((cheb field 64 p).scale (16*n))

def factor (n : ℕ) : ℤ := 2^(87*(n+2)-(106-3*n))
def diff (p : List ℕ) (m n i : ℕ) : Block :=
  Block.plus field (collect p n m) ((left m n i).scale (-factor n))

def slots (n : ℕ) := 128*(n+2)+1
def margin (n : ℕ) : ℕ := 2^(87*(n+2)+3*n-75)
def check (p : List ℕ) (m n i : ℕ) :=
  decide ((Sap.coeffs m n i).length ≤ 65) &&
    Block.test field (slots n) (margin n) (diff p m n i)

def panel (p : List ℕ) (m i : ℕ) := (List.range 10).all (fun n => check p m n i)

end
end VortexM2.Frond
