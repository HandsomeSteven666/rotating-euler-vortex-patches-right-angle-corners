import VortexM2.HollyModels

open Filter Set
namespace VortexM2.Holly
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
variable {q₁ q₂ : Pair} {f g : ℝ → ℂ}

structure Word where
  wide : ℕ
  tight : ℕ

def reduced (t : ℝ) := (t-80)/48

def Word.test (p : Word) := check 0 1536 (Petal.entries p.wide) (Petal.entries p.tight) 120 1
def Word.val (p : Word) (t : ℝ) := atTime p.wide t
def Word.eval (p : Word) := Petal.poly p.tight

theorem inside (ht : t ∈ Icc (32:ℝ) 128) : reduced t ∈ Icc (-1:ℝ) 1 := by
  rw [reduced]
  constructor <;> linarith only [ht.1,ht.2]

theorem word_ok {p : Word} (hc : p.test = true) (ht : t ∈ Icc (32:ℝ) 128) :
    |p.val t-p.eval (reduced t)| ≤ 1/2^90 := by
  unfold Word.test at hc
  have h := sound hc (inside ht)
  rw [Int.cast_one,one_mul,show arg 0 1536 (reduced t) = loc t by
    norm_num [arg,reduced,loc];ring] at h
  exact h

structure Field where
  r : Word
  i : Word

def Field.code (v : Field) : Pair := ⟨Petal.code v.r.tight,Petal.code v.i.tight⟩
def Field.eval (v : Field) (y : ℝ) : ℂ := ⟨v.r.eval y,v.i.eval y⟩
def Field.val (v : Field) (t : ℝ) : ℂ := ⟨v.r.val t,v.i.val t⟩
def Field.test (v : Field) := v.r.test && v.i.test
def Field.size (v : Field) (n : ℕ) :=
  decide (v.code.re.cost+v.code.im.cost ≤ n*2^121)

theorem field_ok (v : Field) : Represents v.code (2^121) v.eval :=
  ⟨Petal.code_ok _,Petal.code_ok _⟩

variable {v₀ v₁ v₂ : Field}

theorem drift (hc : v₀.test = true) (ht : t ∈ Icc (32:ℝ) 128) :
    ‖v₀.val t-v₀.eval (reduced t)‖ ≤ 1/2^89 := by
  rw [Field.test,Bool.and_eq_true] at hc
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im]
  exact (add_le_add (word_ok hc.1 ht) (word_ok hc.2 ht)).trans (by norm_num)

theorem size_ok (hs : v₀.size n = true) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖v₀.eval y‖ ≤ n := by
  rw [Field.size,decide_eq_true_eq] at hs
  have h : ((v₀.code.re.cost+v₀.code.im.cost:ℤ):ℝ) ≤ n*2^121 := by exact_mod_cast hs
  linarith only [h,Petal.max_norm (field_ok v₀) (by norm_num) hy]

end
end VortexM2.Holly
