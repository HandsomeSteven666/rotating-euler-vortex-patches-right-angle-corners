import VortexM2.ReedBounds

open Filter Set
namespace VortexM2.Reed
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

open Flax (band)
open Willow (edge)

def face (s : Bool) (v : Rows) := edge s (unpack v)

def compareEdge (s : Bool) (n : ℤ) (v u : Rows) :=
  Block.test 144 65 256
    (Block.plus 144 ((Frond.cheb 144 32 (face s v)).scale n)
      ((Frond.cheb 144 32 (face (!s) u)).scale (-1)))

def comparePair (s : Bool) (n : ℤ) (v u : Pair) :=
  compareEdge s n v.r u.r && compareEdge s n v.i u.i

def aligned (s : Bool) (v u : Tile) :=
  comparePair s 1 v.d u.d && comparePair s 1 v.h u.h

def atEnd (s : Bool) : ℝ := if s then 1 else -1

variable {r : ℕ} {v₁ v₂ : Rows} {n₀ : ℤ} {side : Bool} {c₁ c₂ : Pair}

theorem face_ok (hv : sized r v₁ = true) (s : Bool) :
    Exact 144 (Frond.cheb 144 32 (face s v₁)) (fun y => 2^95*entry v₁ (atEnd s) y) := by
  have hh : (face s v₁).length ≤ 32+1 := by
    simpa [face,edge] using (rows_ok hv).2
  apply (Frond.exact_cheb 144 hh).congr
  intro y
  rw [face,Willow.edge_eq,entry,atEnd]
  ring

theorem closeEdge (hv : sized r v₁ = true) (hu : sized r v₂ = true)
    (hc : compareEdge side n₀ v₁ v₂ = true) (hy : y ∈ Icc (-1:ℝ) 1) :
    |(n₀:ℝ)*entry v₁ (atEnd side) y-entry v₂ (atEnd (!side)) y| ≤ 1/2^80 := by
  have h := ((face_ok hv side).scale n₀).plus ((face_ok hu (!side)).scale (-1))
  have hh := h.bound hc hy
  push_cast at hh
  rw [abs_le] at hh ⊢
  constructor <;> linarith only [hh.1,hh.2]

theorem closePair (hv : valid r c₁ = true) (hu : valid r c₂ = true)
    (hc : comparePair side n₀ c₁ c₂ = true) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖(n₀:ℂ)*c₁.val (atEnd side) y-c₂.val (atEnd (!side)) y‖ ≤ 1/2^79 := by
  rw [valid,Bool.and_eq_true] at hv hu
  rw [comparePair,Bool.and_eq_true] at hc
  have hh := add_le_add (closeEdge hv.1 hu.1 hc.1 hy) (closeEdge hv.2 hu.2 hc.2 hy)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simpa [Pair.val,Complex.mul_re,Complex.mul_im] using
    hh.trans (by norm_num : (1:ℝ)/2^80+1/2^80 ≤ 1/2^79)

def tight (z : Pair) := decide ((cell false z.r).cost + (cell false z.i).cost ≤ 4*2^96)

theorem tight_ok (hs : valid 4 c₁ = true) (ht : tight c₁ = true)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) : ‖c₁.val x y‖ ≤ 4 := by
  rw [tight,decide_eq_true_eq] at ht
  rw [valid,Bool.and_eq_true] at hs
  have h : ((cell false c₁.r).cost:ℝ)+((cell false c₁.i).cost:ℝ) ≤ 4*2^96 := by
    exact_mod_cast ht
  have hv := cost (entry_ok hs.1) (by change 2*51 < width;decide) hx hy
  have hu := cost (entry_ok hs.2) (by change 2*51 < width;decide) hx hy
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2^96)] at hv hu
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  change |entry c₁.r x y|+|entry c₁.i x y| ≤ 4
  linarith only [h,hv,hu]

end
end VortexM2.Reed
