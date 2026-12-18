import VortexM2.HemlockRatio

open Filter Set
namespace VortexM2.Cypress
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
open Petal (sub mul bounded sub_ok mul_ok)
open Bud (scalar scalar_ok)
open Ilex (add add_ok int_ok repack number number_ok Step residual tail series extend)
variable {q₁ q₂ : Pair} {f g : ℝ → ℂ}

def code (w : ℕ) := Frond.cheb field 41 (Spruce.row w)
def pair (w : Spruce.Pair) : Pair := ⟨code w.r,code w.i⟩

theorem code_ok (w : ℕ) : Exact field (code w) (fun y => 2^103*Spruce.atY w y) := by
  apply (Frond.exact_cheb field (D:=41) (Frond.length 42 w)).congr
  intro y
  unfold Spruce.atY Spruce.row Calyx.value
  ring

theorem pair_ok (w : Spruce.Pair) : Represents (pair w) (2^103) w.val :=
  ⟨code_ok w.r,code_ok w.i⟩

def test (k : ℕ) (D N W U : Pair) := bounded (residual k D N W U) 165 (2^128)

variable {D N : Pair} {d₁ n₁ : ℝ → ℂ}

theorem checked (hd : Represents D (2^103) d₁) (hn : Represents N (2^103) n₁)
    (hw : Represents q₁ (2^103) f) (hu : Represents q₂ (2^103) g)
    (ht : test k D N q₁ q₂ = true) (hy : y ∈ Icc (-1:ℝ) 1) :
    Step k (d₁ y) (n₁ y) (f y) (g y) := by
  have hh := int_ok (add_ok (hd.times hw) (hn.times hu)) ↑(k+1 : ℕ)
  have he := mul_ok hn (2^103)
  rw [Int.cast_pow,Int.cast_ofNat] at he
  have ha := Petal.packed (sub_ok hh he) (by positivity) ht hy
  unfold Step
  rw [Int.cast_natCast] at ha
  norm_num only [Nat.cast_ofNat,Nat.cast_pow] at ha
  linarith only [ha]

def first : List Spruce.Pair → Pair
  | [] => number 0 0
  | w::_ => pair w

def view : List Spruce.Pair → ℝ → ℂ
  | [] => fun _ => 0
  | w::_ => w.val

theorem first_ok (p : List Spruce.Pair) : Represents (first p) (2^103) (view p) := by
  cases p with
  | nil =>
    rw [view,first]
    exact number_ok (by simp) (by simp)
  | cons w p => exact pair_ok w

def check (D N : Pair) (k : ℕ) : List Spruce.Pair → Bool
  | [] => true
  | w::p => test k D N (pair w) (first p) && check D N (k+1) p

def valid (D N : Pair) (n : ℕ) (p : List Spruce.Pair) :=
  decide (p.length = n) && check D N 0 p

theorem run (hd : Represents D (2^103) d₁) (hn : Represents N (2^103) n₁)
    (hy : y ∈ Icc (-1:ℝ) 1) (hr : Yew.Ratio z (d₁ y) (n₁ y))
    {p₁ : List Spruce.Pair} (ht : check D N k p₁ = true) :
    Willow.Close (tail z k p₁.length) (view p₁ y) 2 (1/2^65) := by
  induction p₁ generalizing k with
  | nil => constructor <;> norm_num [view,tail]
  | cons w p ih =>
    rw [check,Bool.and_eq_true] at ht
    exact extend hr (checked hd hn (pair_ok w) (first_ok p) ht.1 hy) (ih ht.2)

theorem sound (hd : Represents D (2^103) d₁) (hn : Represents N (2^103) n₁)
    (hy : y ∈ Icc (-1:ℝ) 1) (hr : Yew.Ratio z (d₁ y) (n₁ y))
    {p₁ : List Spruce.Pair} (ht : valid D N n p₁ = true) :
    Willow.Close (Complex.logTaylor (n+1) z) (view p₁ y) 2 (1/2^65) := by
  rw [valid,Bool.and_eq_true,decide_eq_true_eq] at ht
  rw [series,← ht.1]
  exact run hd hn hy hr ht.2

end
end VortexM2.Cypress
