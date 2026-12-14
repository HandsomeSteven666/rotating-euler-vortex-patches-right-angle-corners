import VortexM2.PackedRowKernel

/-! Integer checks shared by the three 128-node Woodbury certificates.
The direct specification uses the original R rows and Q columns. Only the
implementation of the inner product is replaced in the packed checker. -/

namespace VortexM2.FiniteCert
open Packed

structure Data where
  rows : Array (Array Int)
  cols : Array (Array Int)
  radii : Array Int
  delta : Array Int
  weights : Array Int
  envelope : Array Int

structure Caps where
  defect : Int
  norm : Int
  mass : Int
  weighted : Int
  localCap : Int

def row (d : Data) (i : Nat) : List Int := (d.rows.getD i #[]).toList
def col (d : Data) (k : Nat) : List Int := (d.cols.getD k #[]).toList
def absZ (x : Int) : Int := if x < 0 then -x else x

def exactDot (d : Data) (i k : Nat) : Int :=
  ((row d i).zipWith (· * ·) (col d k)).sum

def rowNorm (r : List Int) : Int := (r.map absZ).sum

def debt (r : List Int) (a : Array Int) : Int :=
  (r.zipWith (fun x y => absZ x * y) a.toList).sum

def midDefect (i : Nat) (p : Nat → Int) : Int :=
  ((List.range 128).map fun k =>
    absZ ((if k = i then 1000000000000000000000000 else 0) - p k)).sum

def rc (r : List Int) (p : Nat → Int) : List Int :=
  ((List.range 128).map p).zipWith (fun v x => absZ (v - x * 1000000000000)) r

def defect24 (d : Data) (i : Nat) (p : Nat → Int) : Int :=
  midDefect i p + debt (row d i) d.radii

def mass27 (d : Data) (i : Nat) (p : Nat → Int) : Int :=
  1000 * (rc (row d i) p).sum + debt (row d i) d.delta

def moment30 (d : Data) (i : Nat) (p : Nat → Int) : Int :=
  ((rc (row d i) p).zipWith (· * ·) d.weights.toList).sum + 300 * debt (row d i) d.delta

def cell (d : Data) (k : Nat) : Int := d.envelope.getD k 0 * 1000000000000000000000000

def within (d : Data) (b : Caps) (i : Nat) (p : Nat → Int) : Bool :=
  let z := moment30 d i p
  decide (defect24 d i p < b.defect ∧ rowNorm (row d i) ≤ b.norm ∧
    mass27 d i p ≤ b.mass ∧ z ≤ b.weighted ∧
    cell d i + z ≤ b.localCap ∧ cell d (i+1) + z ≤ b.localCap)

def encode (x : Int) : Nat := (x + Int.ofNat bias).toNat
def inRange (x : Int) : Bool := decide (-Int.ofNat bias ≤ x ∧ x < Int.ofNat bias)
def link (r : List Int) (qs : List Nat) : Terms :=
  r.zipWith (fun x y => (encode x, y)) qs

def project (qs : List Nat) (k : Nat) : List Int :=
  qs.map fun q => Int.ofNat (lane q k) - Int.ofNat bias

def columnOK (d : Data) (qs : List Nat) (k : Nat) : Bool :=
  decide (col d k = project qs k)

def rowOK (d : Data) (b : Caps) (qs : List Nat) (i : Nat) : Bool :=
  let r := row d i
  decide (r.length = 128) && r.all inRange && within d b i (fast (link r qs))

def sizes (d : Data) : Bool :=
  decide (d.rows.size = 128 ∧ d.cols.size = 128 ∧ d.radii.size = 128 ∧ d.delta.size = 128 ∧
    d.weights.size = 128 ∧ d.envelope.size = 128)

def gridAt (d : Data) (h : Array Int) (k : Nat) : Bool :=
  let l := h.getD k 0
  let r := h.getD (k+1) 0
  let w := d.envelope.getD k 0
  let v := d.envelope.getD (k+1) 0
  let a := d.weights.getD k 0
  decide (0 < l ∧ 0 ≤ r ∧ 0 < w ∧ w ≤ 300000 ∧ 0 ≤ a ∧ a ≤ 300000 ∧
    l*w + r*v ≤ (l+r)*a ∧ 0 ≤ d.radii.getD k 0 ∧ 0 ≤ d.delta.getD k 0)

/-- Split the kernel proof into independent reductions of single rows. -/
def first (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && first p n

theorem extend {p : Nat → Bool} {n : Nat}
    (h : first p n = true) (hp : p n = true) : first p (n+1) = true := by
  rw [first, hp, h]; rfl

theorem entry {p : Nat → Bool} {n : Nat} (h : first p n = true) (i : Nat)
    (hi : i < n) : p i = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    rw [first, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih h.2 hlt
    · exact h.1

structure Checked (d : Data) (b : Caps) (qs : List Nat) : Prop where
  size : sizes d = true
  len : qs.length = 128
  validQ : valid (pair 0 qs) 128 = true
  cols : first (columnOK d qs) 128 = true
  rows : first (rowOK d b qs) 128 = true

end VortexM2.FiniteCert
