import VortexM2.MyrtleLift

open Filter Set
namespace VortexM2.Myrtle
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

open Willow (Close same)
variable {O O₀ E S V₀ T₀ X₀ Y₀ D H J K : ℂ} {α β γ δ ε η ρ : ℝ}
open Laurel (time band State Near ideal)
structure Pair where
  r : Input
  i : Input

structure Panel where
  e : Input
  v : Pair
  u : Pair
  g : Pair
  sq : Pair
  vg : Pair
  vu : Pair

def Pair.val (p : Pair) (x y : ℝ) : ℂ := ⟨p.r.atPoint x y,p.i.atPoint x y⟩

def Panel.val (p : Panel) (x y : ℝ) : State :=
  ⟨p.e.atPoint x y,p.v.val x y,p.u.val x y,p.g.val x y,p.sq.val x y,
    p.vg.val x y,p.vu.val x y⟩

def verify (j : ℕ) (p : Input) (w : Holly.Word) :=
  test (band j) p (Petal.entries w.wide)

def Pair.test (j : ℕ) (p : Pair) (w : Holly.Field) :=
  verify j p.r w.r && verify j p.i w.i

def check (m j : ℕ) (p : Panel) :=
  let q := Holly.data m
  verify j p.e q.e && p.v.test j (q.v m) && p.u.test j q.u && p.g.test j q.g &&
    p.sq.test j q.sq && p.vg.test j q.vg && p.vu.test j q.vu

theorem arg_eq (j : ℕ) (x y : ℝ) :
    arg (band j) x y = Holly.loc (time (band j) x y) := by
  rw [arg,Holly.loc,time,Laurel.outer,Flax.tau]
  ring

theorem input_ok {p : Input} {w : Holly.Word}
    (hc : verify j p w = true) (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    |w.val (time (band j) x y)-p.atPoint x y| ≤ 1/2^81 := by
  have hh := sound (Laurel.pos j) hc hx hy
  rw [arg_eq,abs_sub_comm] at hh
  exact hh

theorem pair_ok {p : Pair} {w : Holly.Field}
    (hc : p.test j w = true) (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖w.val (time (band j) x y)-p.val x y‖ ≤ 1/2^78 := by
  rw [Pair.test,Bool.and_eq_true] at hc
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im]
  exact (add_le_add (input_ok hc.1 hx hy) (input_ok hc.2 hx hy)).trans (by norm_num)

theorem checked {p : Panel} (hc : check m j p = true)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    Near (ideal m (time (band j) x y)) (p.val x y) := by
  simp only [check,Bool.and_eq_true] at hc
  refine ⟨?_,pair_ok hc.1.1.1.1.1.2 hx hy,pair_ok hc.1.1.1.1.2 hx hy,
    pair_ok hc.1.1.1.2 hx hy,pair_ok hc.1.1.2 hx hy,pair_ok hc.1.2 hx hy,pair_ok hc.2 hx hy⟩
  simp only [ideal,Panel.val,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (input_ok hc.1.1.1.1.1.1 hx hy).trans (by norm_num)

end
end VortexM2.Myrtle
