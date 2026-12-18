import VortexM2.LarchCode

open Filter Set
namespace VortexM2.Larch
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

open Willow (shiftAt phase angle_close shift_close small Close close same norm_slope norm_vector)
open Hazel (Rows Pair Tile unpack entry)
open Willow (edge)

def face (s : Bool) (v : Rows) := edge s (unpack v)

def compareEdge (s : Bool) (n : ℤ) (v u : Rows) :=
  Block.test 144 65 256
    (Block.plus 144 ((Frond.cheb 144 32 (face s v)).scale n)
      ((Frond.cheb 144 32 (face (!s) u)).scale (-1)))

def comparePair (s : Bool) (n : ℤ) (v u : Pair) :=
  compareEdge s n v.r u.r && compareEdge s n v.i u.i

def aligned (s : Bool) (v u : Tile) :=
  comparePair s 1 v.d u.d && comparePair s 4 v.h u.h

def atEnd (s : Bool) : ℝ := if s then 1 else -1

variable {v₁ v₂ : Rows} {n₀ : ℤ} {side : Bool} {c₁ c₂ : Pair}

theorem face_ok (hv : Hazel.sized v₁ = true) (s : Bool) :
    Exact 144 (Frond.cheb 144 32 (face s v₁)) (fun y => 2^103*entry v₁ (atEnd s) y) := by
  have hh : (face s v₁).length ≤ 32+1 := by
    simpa [face,edge] using (Hazel.rows_ok hv).2
  apply (Frond.exact_cheb 144 hh).congr
  intro y
  rw [face,Willow.edge_eq,entry,atEnd]
  ring

theorem closeEdge (hv : Hazel.sized v₁ = true) (hu : Hazel.sized v₂ = true)
    (hc : compareEdge side n₀ v₁ v₂ = true) (hy : y ∈ Icc (-1:ℝ) 1) :
    |(n₀:ℝ)*entry v₁ (atEnd side) y-entry v₂ (atEnd (!side)) y| ≤ 1/2^88 := by
  have h := ((face_ok hv side).scale n₀).plus ((face_ok hu (!side)).scale (-1))
  have hh := h.bound hc hy
  push_cast at hh
  rw [abs_le] at hh ⊢
  constructor <;> linarith only [hh.1,hh.2]

theorem closePair (hv : Hazel.valid c₁ = true) (hu : Hazel.valid c₂ = true)
    (hc : comparePair side n₀ c₁ c₂ = true) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖(n₀:ℂ)*c₁.val (atEnd side) y-c₂.val (atEnd (!side)) y‖ ≤ 1/2^87 := by
  rw [Hazel.valid,Bool.and_eq_true] at hv hu
  rw [comparePair,Bool.and_eq_true] at hc
  have hh := add_le_add (closeEdge hv.1 hu.1 hc.1 hy) (closeEdge hv.2 hu.2 hc.2 hy)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simpa [Pair.val,Complex.mul_re,Complex.mul_im] using
    hh.trans (by norm_num : (1:ℝ)/2^88+1/2^88 ≤ 1/2^87)

end
end VortexM2.Larch
