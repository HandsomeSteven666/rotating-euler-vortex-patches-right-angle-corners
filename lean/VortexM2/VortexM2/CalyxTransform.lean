import VortexM2.PollenModels

open Filter Set
namespace VortexM2.Calyx
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Bud (scalar scalar_ok)
open Graded (place table codes edge)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

set_option exponentiation.threshold 16384

def width := 9216
def scale : ℤ := 2^113
def linear (a b : ℤ) := Frond.cheb width 1 [a,b]
def arg (a b : ℤ) (x : ℝ) := ((a:ℝ)+b*x)/2^112

def advance (x u v : Block) :=
  Block.plus width ((x.times v).scale 2) (u.scale (-(scale^2)))

def read (x : Block) : ℕ → Block → Block → Poly → Block
  | _, _, _, [] => scalar 0
  | i, u, v, a::p => Block.plus width (u.scale (a*scale^(76-i)))
      (read x (i+1) v (advance x u v) p)

def transform (a b : ℤ) (p : Poly) := read (linear a b) 0 (scalar 1) (linear a b) p

def row (w : ℕ) := Graded.unpack 77 w
def image (w : ℕ) (x : ℝ) := (terms 0 (row w)).eval x/2^108
def bit (k : ℕ) : ℕ := 1 <<< k

def scan (k n q : ℕ) (b : Block) :=
  let m := (bit (k*n)-1)/(bit k-1)
  let x := b.word+(q:ℤ)*m
  decide (2*b.cost < bit k) && (decide (0 < k) && decide (2*q < bit k) &&
    decide (0 ≤ x) && decide (x.toNat &&& ((2*q-1)*m) = x.toNat))

theorem bit_eq (k : ℕ) : bit k = 2^k := by rw [bit,Nat.shiftLeft_eq,one_mul]

theorem scan_eq (k n q : ℕ) (b : Block) : scan k n q b = Block.test k n q b := by
  simp only [scan,Block.test,Mask.accept,Mask.spread,Mask.radix,bit,Nat.shiftLeft_eq,one_mul]

def delta (a b : ℤ) (p : Poly) (e w : ℕ) :=
  Block.plus width (transform a b p) ((Frond.cheb width 76 (row w)).scale (-↑(bit (8479+e))))

def check (a b : ℤ) (p : Poly) (e w : ℕ) :=
  decide (p.length ≤ 77) && scan width 153 (bit (8498+e)) (delta a b p e w)

variable {a₀ b₀ : ℤ} {u₀ v₀ : Block}
def symbol (a b : ℤ) (i : ℕ) (x : ℝ) := (scale:ℝ)^i*chebEval i (arg a b x)

theorem input (a b : ℤ) : Exact width (linear a b) (symbol a b 1) := by
  apply (Frond.exact_cheb _ (D:=1) (by simp : [a,b].length ≤ 1+1)).congr
  intro x
  simp only [symbol,terms,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    ← chebEval_eq_poly,Polynomial.eval_zero,chebEval,pow_one,scale,arg]
  push_cast
  ring

theorem next (hu : Exact width u₀ (symbol a₀ b₀ i)) (hv : Exact width v₀ (symbol a₀ b₀ (i+1))) :
    Exact width (advance (linear a₀ b₀) u₀ v₀) (symbol a₀ b₀ (i+2)) := by
  apply ((((input a₀ b₀).times hv).scale 2).plus (hu.scale (-(scale^2)))).congr
  intro x
  simp only [symbol,chebEval,pow_one,pow_succ]
  push_cast
  ring

theorem encode (hu : Exact width u₀ (symbol a₀ b₀ i)) (hv : Exact width v₀ (symbol a₀ b₀ (i+1)))
    (hl : i+A.length ≤ 77) :
    Exact width (read (linear a₀ b₀) i u₀ v₀ A)
      (fun x => (scale:ℝ)^76*(terms i A).eval (arg a₀ b₀ x)) := by
  induction A generalizing i u₀ v₀ with
  | nil =>
    rw [read]
    apply (scalar_ok _ _).congr
    intro x
    simp [terms]
  | cons l p ih =>
    rw [List.length_cons] at hl
    rw [read]
    apply ((hu.scale _).plus (ih hv (next hu hv) (by omega))).congr
    intro x
    rw [symbol,terms,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,← chebEval_eq_poly,
      Int.cast_mul,Int.cast_pow,← mul_assoc, mul_assoc (l:ℝ),← pow_add,
      Nat.sub_add_cancel (by omega : i ≤ 76)]
    ring

end
end VortexM2.Calyx
