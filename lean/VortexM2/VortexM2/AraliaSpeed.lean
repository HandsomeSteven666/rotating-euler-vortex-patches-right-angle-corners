import VortexM2.AraliaUnits

open Filter Set
namespace VortexM2.Aralia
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

open Acacia (Pair atY row)
open Tamarix (column theta)
open Sorbus (site)
variable {v : Pair} {l₀ : ℤ} {w u : ℕ}

def slope (w : ℕ) (y : ℝ) := (terms 0 (row w)).derivative.eval y/2^102
def speedV (v : Pair) (y : ℝ) : ℂ := ⟨slope v.r y,slope v.i y⟩

def stepCode (m : ℕ) (l : ℤ) (u w : ℕ) :=
  let e := Frond.cheb field 49 (Tamarix.row (column m).e)
  Block.plus field ((Frond.derivBlock field 71 (row u)).scale (2^112))
    ((e.times (code w)).scale (5*l))

def checkRate (m : ℕ) (l : ℤ) (v : Pair) :=
  Block.test field 243 (2^127) (stepCode m (-l) v.r v.i) &&
    Block.test field 243 (2^127) (stepCode m l v.i v.r)

theorem step_ok (m : ℕ) (l : ℤ) (u w : ℕ) :
    Exact field (stepCode m l u w) (fun y =>
      2^214*(slope u y + 5*l*theta m y*atY w y)) := by
  have ha := Frond.exact_deriv (k:=field) (D:=71) (by decide) (Frond.length 72 u)
  have hh := Frond.exact_cheb field (D:=49) (Frond.length 50 (column m).e)
  apply ((ha.scale (2^112)).plus ((hh.times (code_ok w)).scale (5*l))).congr
  intro y
  simp only [slope,row,theta,Tamarix.atY,Tamarix.row,Calyx.value]
  push_cast
  ring

theorem step_bound (ht : Block.test field 243 (2^127) (stepCode m l₀ u w) = true)
    (hy : y ∈ Icc (-1:ℝ) 1) :
    |slope u y + 5*l₀*theta m y*atY w y| ≤ 1/2^79 := by
  have h := (step_ok m l₀ u w).bound ht hy
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2^214)] at h
  push_cast at h
  linarith only [h]

theorem rate_ok (hc : checkRate m l₀ v = true) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖speedV v y+I*↑(5*l₀*theta m y:ℝ)*v.val y‖ ≤ 1/2^78 := by
  rw [checkRate,Bool.and_eq_true] at hc
  have h := (add_le_add (step_bound hc.1 hy) (step_bound hc.2 hy)).trans
    (by norm_num : (1:ℝ)/2^79+1/2^79 ≤ 1/2^78)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  norm_num [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,speedV,Pair.val] at h ⊢
  ring_nf at h ⊢
  exact h

theorem derive (w : ℕ) (y : ℝ) : HasDerivAt (atY w) (slope w y) y :=
  ((terms 0 (row w)).hasDerivAt y).div_const _

theorem vector_deriv (v : Pair) (y : ℝ) : HasDerivAt v.val (speedV v y) y := by
  have he := (derive v.r y).ofReal_comp.add ((derive v.i y).ofReal_comp.mul_const I)
  convert he using 1
  · funext x
    apply Complex.ext <;> simp [Pair.val]
  apply Complex.ext <;> simp [speedV]

end
end VortexM2.Aralia
