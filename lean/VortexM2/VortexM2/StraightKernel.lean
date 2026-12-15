import VortexM2.StraightElementary

open Set MeasureTheory Filter
namespace VortexM2.Straight
noncomputable section
set_option exponentiation.threshold 1024
open LogFit (Block)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {k n j : ℕ} {i : Fin 32} {b₀ : Block}

def atom (a x : ℕ) := Nat.add
  (Nat.mul x (logNat (Nat.add (Nat.mul a a) (Nat.mul x x))))
  (Nat.mul (Nat.mul 2 a) (atan x a))

def signed (a x : ℤ) : ℤ :=
  if x < 0 then -(atom a.natAbs x.natAbs : ℤ) else atom a.natAbs x.natAbs

def tail (n : ℕ) : ℤ :=
  (logNat (Nat.add (Nat.mul FastQ.unit FastQ.unit) (Nat.mul n n)):ℤ) -
    (464 * LogFit.logTwo : ℕ)

def line (a p h : ℤ) := signed a (h-p) - signed a (-p)

def kernel (p u h : ℤ) (q : ℕ) : ℤ :=
  2*signed u h - line (u-Polar.radix) p h - line (u+Polar.radix) p h - 2*p*tail q

theorem atom_eq (a x : ℕ) : atom a x = Polar.atom a x := by
  rw [atom,logNat_eq,atan_eq]
  rfl

theorem signed_eq (a x : ℤ) : signed a x = Polar.signed a x := by
  simp only [signed,atom_eq,Polar.signed]

theorem tail_eq (n : ℕ) : tail n = Polar.tail n := by
  rw [tail,logNat_eq]
  rfl

theorem kernel_eq (p u h : ℤ) (q : ℕ) : kernel p u h q = Polar.kernel p u h q := by
  simp only [kernel,signed_eq,line,tail_eq,Polar.kernel,Polar.line]

def piece (f : ℕ → ℕ → ℕ) (e : List ℕ) (j : ℕ) (b : Block) (k : ℕ) (i : Fin 32) :=
  let v := Nat.mul 48 (LogFit.input j b k i)
  let o := FastQ.offset v
  let n := Nat.sub (f v o) o
  let u := Polar.loc b k i
  ((Nat.mul (Fine.wi i) (Polar.width b k):ℕ):ℤ) *
    kernel (Polar.grid * FastQ.midpoint e j) (u * FastQ.unit) (u * n) n

theorem piece_eq {f : ℕ → ℕ → ℕ} {c : List ℕ} (hf : ∀ x y, f x y = FastQ.fold x y c)
    (e : List ℕ) (j : ℕ) (b : Block) (k : ℕ) (i : Fin 32) :
    piece f e j b k i = Polar.piece c e j b k i := by
  simp only [piece,kernel_eq,hf]
  rfl

end
end VortexM2.Straight
