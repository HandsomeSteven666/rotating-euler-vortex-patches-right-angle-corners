import VortexM2.SageCoords

open Filter Set
namespace VortexM2.Sage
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

structure Pair where
  r : ℕ
  i : ℕ

def row (w : ℕ) := Graded.unpack 33 w
def atY (w : ℕ) := Calyx.value (row w) 102
def Pair.val (p : Pair) (y : ℝ) : ℂ := ⟨atY p.r y,atY p.i y⟩

structure End where
  d : Pair
  h : Pair

def checkL (p : Reed.Pair) (q : Pair) :=
  test a₀ 256 (Reed.unpack p.r) (row q.r) &&
  test a₀ 256 (Reed.unpack p.i) (row q.i)

def checkR (z : ℤ) (p : Hazel.Pair) (q : Pair) :=
  test z 1 (Hazel.unpack p.r) (row q.r) &&
  test z 1 (Hazel.unpack p.i) (row q.i)

structure Book where
  left : End
  right : End
  top : End

def check (m : ℕ) (p : Bool) (v : Book) :=
  let l := Reed.data m 3 p
  let r := Larch.data m false p
  let u := Rowan.data m p
  (checkL l.d v.left.d && checkL l.h v.left.h) &&
  (checkR b₀ r.d v.right.d && checkR b₀ r.h v.right.h) &&
  (checkR c₀ u.d v.top.d && checkR c₀ u.h v.top.h)

variable {p₀ : Reed.Pair} {p₁ : Hazel.Pair} {q₀ : Pair} {z₀ : ℤ}

theorem narrow {p : Cedar.Grid} {w : ℕ} {k : ℤ} (hk : 0 ≤ k) (hn : Near x z₀)
    (hp : p.length ≤ 33) (ht : test z₀ k p (row w) = true) (hy : y ∈ Icc (-1:ℝ) 1) :
    |k*Alder.value 0 p x y/2^102-atY w y| ≤ 1/2^84 := by
  have hh := sum_ok hk hn ht hy 0
  have hl : (p.length:ℝ) ≤ 33 := by exact_mod_cast hp
  rw [atY,Calyx.value,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2^102)]
  linarith only [hh,hl]

theorem left_ok {r : ℕ} (hp : Reed.valid r p₀ = true) (ht : checkL p₀ q₀ = true)
    (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖p₀.val (Flax.coord (Flax.band 3) (Real.log (1/2))) y-q₀.val y‖ ≤ 1/2^83 := by
  rw [Reed.valid,Bool.and_eq_true] at hp
  rw [checkL,Bool.and_eq_true] at ht
  have hh := add_le_add (narrow (by decide) left (Reed.rows_ok hp.1).2 ht.1 hy)
    (narrow (by decide) left (Reed.rows_ok hp.2).2 ht.2 hy)
  have he (x : ℝ) : (↑(256:ℤ):ℝ)*x/2^102 = x/2^94 := by push_cast;ring
  rw [he,he] at hh
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im]
  exact hh.trans (by norm_num)

theorem right_ok (hn : Near x z₀) (hp : Hazel.valid p₁ = true) (ht : checkR z₀ p₁ q₀ = true)
    (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖p₁.val x y-q₀.val y‖ ≤ 1/2^83 := by
  rw [Hazel.valid,Bool.and_eq_true] at hp
  rw [checkR,Bool.and_eq_true] at ht
  have hh := add_le_add (narrow (by decide) hn (Hazel.rows_ok hp.1).2 ht.1 hy)
    (narrow (by decide) hn (Hazel.rows_ok hp.2).2 ht.2 hy)
  simp only [Int.cast_one,one_mul] at hh
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im]
  exact hh.trans (by norm_num)

end
end VortexM2.Sage
