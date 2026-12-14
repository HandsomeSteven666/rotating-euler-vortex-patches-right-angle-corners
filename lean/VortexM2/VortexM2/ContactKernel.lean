/-! Exact compact encoding of adjacent contact cells. Each record contains
the right endpoint followed by two nine-digit margins. The next cell starts
at that endpoint. A chunk repeats its start and end for the chain check. -/
namespace VortexM2.Contact

structure Chunk where
  a : Nat
  c : Nat
  count : Nat
  data : Nat

def stop (scale : Nat) : Nat := 3141592653589793239 * (scale / 1000000000000000000)
def radix (scale : Nat) : Nat := 4 * scale * 1000000000000000000
def right (row : Nat) : Nat := row / 1000000000000000000
def lower (row : Nat) : Nat := (row / 1000000000) % 1000000000
def upper (row : Nat) : Nat := row % 1000000000

def scan (base margin c : Nat) : Nat → Nat → Nat → Bool
  | 0, a, data => (a == c) && (data == 0)
  | n+1, a, data =>
    let r := data % base
    decide (a < right r ∧ margin ≤ lower r ∧ margin ≤ upper r) &&
      scan base margin c n (right r) (data / base)

def chunkOK (scale margin : Nat) (p : Chunk) : Bool :=
  decide (0 < p.count) && scan (radix scale) margin p.c p.count p.a p.data

def chain (c : Nat) : Nat → List Chunk → Bool
  | a, [] => a == c
  | a, p :: ps => (a == p.a) && decide (p.a < p.c) && chain c p.c ps

def complete (scale first startBound count margin : Nat) (ps : List Chunk) : Bool :=
  (decide (0 < scale ∧ 0 < margin ∧ first ≤ startBound ∧ 0 < count ∧
    (ps.map Chunk.count).sum = count) && chain (stop scale) first ps) &&
      ps.all (chunkOK scale margin)

end VortexM2.Contact
