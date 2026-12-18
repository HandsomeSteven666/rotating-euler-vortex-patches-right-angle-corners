import VortexM2.SalixBound
import VortexM2.UlmusInitial
import VortexM2.UlmusCollapse

open Filter Set
namespace VortexM2.Prunus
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

open Frond (Pair Represents)
open Petal (sub bounded mul sub_ok mul_ok)
open Ilex (add add_ok number number_ok int_ok)
open Bud (scalar scalar_ok)
open Cassis (Vector)
open Polynomial (derivative)
variable {q₁ q₂ : Pair} {f g : ℝ → ℂ}

def row (w : ℕ) := Petal.entries w
def atX (w : ℕ) (x : ℝ) := (terms 0 (row w)).eval x / 2^102
def rate (w : ℕ) (x : ℝ) := (derivative (terms 0 (row w))).eval x*(1/8)/2^102
def liftP (v : Vector) (x : ℝ) : ℂ := ⟨atX v.r x,atX v.i x⟩
def rateP (v : Vector) (x : ℝ) : ℂ := ⟨rate v.r x,rate v.i x⟩
def slope (v : Vector) (x : ℝ) := liftP v x-rateP v x

def line (w : ℕ) :=
  Block.plus field ((Petal.code w).scale 4) ((Frond.derivBlock field 76 (row w)).scale (-1))

def code (v : Vector) : Pair := ⟨line v.r,line v.i⟩
def finish (v : Vector) := number (8*Petal.finish v.r) (8*Petal.finish v.i)
def conjCode (q : Pair) : Pair := ⟨q.re,q.im.scale (-1)⟩

theorem line_ok (w : ℕ) :
    Exact field (line w) (fun x => 2^105*(atX w x-rate w x)) := by
  have h := Frond.exact_deriv (k:=field) (D:=76) (by decide) (Frond.length 77 w)
  apply (((Petal.code_ok w).scale _).plus (h.scale _)).congr
  intro x
  unfold atX rate row Petal.poly Petal.entries
  push_cast
  ring

theorem code_ok (v : Vector) : Represents (code v) (2^105) (slope v) :=
  ⟨line_ok _,line_ok _⟩

theorem last (w : ℕ) : atX w 1 = (Petal.finish w:ℝ)/2^102 := by
  simp only [atX,row,Sap.ends_right,Nat.cast_zero,Polynomial.Chebyshev.T_zero,
    Polynomial.eval_one,one_mul,Petal.finish]

theorem finish_ok (v : Vector) : Represents (finish v) (2^105) (fun _ => liftP v 1) := by
  apply number_ok <;> simp only [liftP,last] <;> push_cast <;> ring

theorem conj_ok (hv : Represents q₁ a f) : Represents (conjCode q₁) a (fun x => conj (f x)) := by
  refine ⟨hv.re,?_⟩
  apply (hv.im.scale _).congr
  intro x
  simp

theorem derive (w : ℕ) (t : ℝ) :
    HasDerivAt (fun s => atX w (Salix.loc s)) (rate w (Salix.loc t)) t := by
  have h : HasDerivAt Salix.loc (1/8) t :=
    ((hasDerivAt_id' t).sub_const 12).div_const 8
  exact (((terms 0 (row w)).hasDerivAt (Salix.loc t)).comp t h).div_const _

end
end VortexM2.Prunus
