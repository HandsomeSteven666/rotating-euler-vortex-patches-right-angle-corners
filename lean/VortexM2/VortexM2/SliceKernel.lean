import VortexM2.SignedDensityGrid
import VortexM2.PackedCertKernel

/-! Each width is an exact multiple of 2⁻²³ of the parent cell. The three
bounds are in millionths, rounded outward before packing. -/
namespace VortexM2.Slice
def unit : Nat := 8388608
def base : Nat := 100000000000000000000000000
def width (r : Nat) : Nat := r / 1000000000000000000
def tau (r : Nat) : Nat := r / 1000000000000 % 1000000
def lo (r : Nat) : Nat := r / 1000000 % 1000000
def hi (r : Nat) : Nat := r % 1000000

def safe (k r : Nat) : Bool :=
  decide (0 < width r ∧ Int.ofNat (tau r) ≤ m2Envelope6.getD k 0 ∧
    22800 ≤ lo r ∧ lo r ≤ hi r ∧ hi r ≤ 400000)

def scan (k : Nat) : Nat → Nat → Nat → Bool
  | 0, a, data => (a == unit) && (data == 0)
  | n+1, a, data => safe k (data % base) &&
    scan k n (a + width (data % base)) (data / base)

abbrev Block := Nat × Nat

def validAt (table : List Block) (k : Nat) : Bool :=
  let p := table.getD k (0,0)
  decide (0 < p.1) && scan k p.1 0 p.2

end VortexM2.Slice
