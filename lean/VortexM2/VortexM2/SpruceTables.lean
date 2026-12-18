import VortexM2.SequoiaIntegral

open Filter Set
namespace VortexM2.Spruce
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

open Sage (test Near a₀ b₀ c₀ sum_ok)
structure Pair where
  r : ℕ
  i : ℕ

def row (w : ℕ) := Graded.unpack 42 w
def atY (w : ℕ) := Calyx.value (row w) 102
def Pair.val (p : Pair) (y : ℝ) : ℂ := ⟨atY p.r y,atY p.i y⟩

structure End where
  d : Pair
  h : Pair

def testRow (z : ℤ) (v : Ginkgo.Rows) (w : ℕ) :=
  decide ((Ginkgo.unpack v).length ≤ 42) && test z 256 (Ginkgo.unpack v) (row w)

def slice (z : ℤ) (p : Ginkgo.Pair) (q : Pair) :=
  testRow z p.r q.r && testRow z p.i q.i

structure Book where
  left : End
  right : End
  top : End

def check (m : ℕ) (p : Bool) (v : Book) :=
  let l := Ginkgo.data m 3 p
  let r := Ginkgo.data m 4 p
  let u := Ginkgo.data m 7 p
  (slice a₀ l.d v.left.d && slice a₀ l.h v.left.h) &&
  (slice b₀ r.d v.right.d && slice b₀ r.h v.right.h) &&
  (slice c₀ u.d v.top.d && slice c₀ u.h v.top.h)

variable {p₀ : Ginkgo.Pair} {q₀ : Pair} {z₀ : ℤ}

theorem narrow {p : Cedar.Grid} {w : ℕ} {k : ℤ} (hk : 0 ≤ k) (hn : Near x z₀)
    (hp : p.length ≤ 42) (ht : test z₀ k p (row w) = true) (hy : y ∈ Icc (-1:ℝ) 1) :
    |k*Alder.value 0 p x y/2^102-atY w y| ≤ 1/2^84 := by
  have hh := sum_ok hk hn ht hy 0
  have hl : (p.length:ℝ) ≤ 42 := by exact_mod_cast hp
  rw [atY,Calyx.value,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2^102)]
  linarith only [hh,hl]

theorem close (hn : Near x z₀) (ht : slice z₀ p₀ q₀ = true) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖p₀.val x y-q₀.val y‖ ≤ 1/2^83 := by
  simp only [slice,testRow,Bool.and_eq_true,decide_eq_true_eq] at ht
  have hh := add_le_add (narrow (by decide) hn ht.1.1 ht.1.2 hy)
    (narrow (by decide) hn ht.2.1 ht.2.2 hy)
  have he (x : ℝ) : (↑(256:ℤ):ℝ)*x/2^102 = x/2^94 := by push_cast;ring
  rw [he,he] at hh
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im]
  exact hh.trans (by norm_num)

end
end VortexM2.Spruce
