import VortexM2.PanelKernel

/-! Integer enclosures. All angle, sample and dot product certificates are
checked by kernel reduction. The archive is not part of the trusted base. -/
namespace VortexM2.Nodes
open TracePanel

def readWord (w p i : Nat) : Nat := (p / 2^(w*i)) % 2^w
def cosine (p i : Nat) : Int := (readWord 56 p i : Int) - 36028797018963968
def err (i : Nat) := 10 * i^3

def testAngle (p i : Nat) : Bool :=
  let j := i/2
  let k := i-j
  decide ((cosine p i).natAbs ≤ 10000000000000000 ∧ err i ≤ 10000000000 ∧
    (2 ≤ i → (2*cosine p j*cosine p k -
      (cosine p i + cosine p (k-j))*10000000000000000).natAbs ≤ 40000000000000000 ∧
      2*(err j + err k) + err (k-j) + 4 ≤ err i))

def allAngles (p : Nat) : Nat → Bool
  | 0 => true
  | i+1 => testAngle p i && allAngles p i

structure Samples where
  centers : Nat
  radii : Nat

def mid (s : Samples) (i : Nat) : Int := (readWord 36 s.centers i : Int) - 34359738368
def rad (s : Samples) (i : Nat) : Nat := readWord 32 s.radii i

def cost (s : Samples) : Nat → Nat
  | 0 => 0
  | i+1 => cost s i + ((mid s i).natAbs + rad s i)*10000000000

def idx (n k i : Nat) := k*(2*i+1)%(4*n)

def dot (p : Nat) (s : Samples) (n k : Nat) : Nat → Int
  | 0 => 0
  | i+1 => dot p s n k i + mid s i * cosine p (idx n k i)

def spread (p : Nat) (s : Samples) (n k : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => spread p s n k i + rad s i * (cosine p (idx n k i)).natAbs

def checkOne (p : Nat) (s : Samples) (n k cap : Nat) :=
  decide ((if k = 0 then 1 else 2) *
    ((dot p s n k n).natAbs + (cost s n + spread p s n k n)) ≤ cap*n*100000000000000000000)

def checkList (p : Nat) (s : Samples) (n k : Nat) : List Nat → Bool
  | [] => true
  | c::cs => checkOne p s n k c && checkList p s n (k+1) cs

structure Tables where
  a : Nat
  b : Nat
  c : Nat

def table (t : Tables) (n : Nat) := if n = 56 then t.a else if n = 72 then t.b else t.c

def valid (t : Tables) (s : Samples) (v : List Nat) :=
  let n := v.length
  (n == 56 || n == 72 || n == 128) && checkList (table t n) s n 0 v

def checkPanels (t : Tables) : List Samples → List Panel → Bool
  | [], [] => true
  | s::ss, p::ps => valid t s p.coeffs && checkPanels t ss ps
  | _,_ => false

end VortexM2.Nodes
