/-!
A signed matrix row times a block of columns. Each entry has bias 2^41.
The left row uses 42-bit words. Right rows and their product use 96-bit words.
PackedRowSound proves correctness independently of the certificate generator.
-/
namespace VortexM2.Packed

def bias : Nat := 2199023255552
def radix : Nat := 4398046511104
def base : Nat := 79228162514264337593543950336

def lane (x k : Nat) : Nat := (x / base ^ k) % base

abbrev Terms := List (Nat × Nat)

def pair (r : Nat) : List Nat → Terms
  | [] => []
  | q :: qs => (r % radix, q) :: pair (r / radix) qs

def dot : Terms → Nat
  | [] => 0
  | (a, x) :: rest => a * x + dot rest

def leftSum : Terms → Nat
  | [] => 0
  | (a, _) :: rest => a + leftSum rest

def rightSum : Terms → Nat
  | [] => 0
  | (_, x) :: rest => x + rightSum rest

def decode (prod lsum rsum len k : Nat) : Int :=
  Int.ofNat (lane prod k + len * bias * bias) -
    Int.ofNat (bias * (lsum + lane rsum k))

def fast (xs : Terms) : Nat → Int :=
  decode (dot xs) (leftSum xs) (rightSum xs) xs.length

def slow (k : Nat) : Terms → Int
  | [] => 0
  | (a, x) :: rest =>
    (Int.ofNat a - Int.ofNat bias) * (Int.ofNat (lane x k) - Int.ofNat bias) + slow k rest

/-- No input lane may exceed 42 bits, including the top lane. -/
def wordsOK (x : Nat) : Nat → Bool
  | 0 => x == 0
  | n + 1 => decide (x % base < radix) && wordsOK (x / base) n

def valid (xs : Terms) (width : Nat) : Bool :=
  decide (xs.length ≤ 128) &&
    xs.all (fun t => decide (t.1 < radix) && wordsOK t.2 width)

end VortexM2.Packed
