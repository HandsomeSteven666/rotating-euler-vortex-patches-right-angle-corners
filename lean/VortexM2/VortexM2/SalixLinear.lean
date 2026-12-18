import VortexM2.CassisCompare

open Filter Set
namespace VortexM2.Salix
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start budget)
open Elm (late main)
open Ash (major shift)
open Complex (I)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Bud (scalar scalar_ok)
def width := 1280
def scale : ℤ := 2^8
def linear (a b : ℤ) := Frond.cheb width 1 [a,b]
def arg (a b : ℤ) (x : ℝ) := ((a:ℝ)+b*x)/2^7

def advance (x u v : Block) :=
  Block.plus width ((x.times v).scale 2) (u.scale (-(scale^2)))

def read (x : Block) : ℕ → Block → Block → Poly → Block
  | _, _, _, [] => scalar 0
  | i, u, v, a::p => Block.plus width (u.scale (a*scale^(104-i)))
      (read x (i+1) v (advance x u v) p)

def transform (a b : ℤ) (p : Poly) := read (linear a b) 0 (scalar 1) (linear a b) p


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
    (hl : i+A.length ≤ 105) :
    Exact width (read (linear a₀ b₀) i u₀ v₀ A)
      (fun x => (scale:ℝ)^104*(terms i A).eval (arg a₀ b₀ x)) := by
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
      Nat.sub_add_cancel (by omega : i ≤ 104)]
    ring


theorem trans_ok (a b : ℤ) (hl : A.length ≤ 105) :
    Exact width (transform a b A) (fun x => (scale:ℝ)^104*(terms 0 A).eval (arg a b x)) := by
  have he : Exact width (scalar 1) (symbol a b 0) := by
    apply (scalar_ok _ _).congr
    intro x
    simp [symbol,chebEval]
  exact encode he (input a b) (by omega)

end
end VortexM2.Salix
