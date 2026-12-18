import VortexM2.CassisLift

open Filter Set
namespace VortexM2.Cassis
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

open Laurel (band State)
structure Pair where
  r : Input
  i : Input

structure Panel where
  e : Input
  v : Pair
  u : Pair
  g : Pair

def Pair.val (p : Pair) (x y : ℝ) : ℂ := ⟨p.r.atPoint x y,p.i.atPoint x y⟩

def Panel.val (p : Panel) (x y : ℝ) : State :=
  ⟨p.e.atPoint x y,p.v.val x y,p.u.val x y,p.g.val x y,0,0,0⟩

def verify (j : ℕ) (p : Input) (w : ℕ) :=
  plane (band j) p (Petal.entries w)

def Pair.test (j : ℕ) (p : Pair) (w : Vector) :=
  verify j p.r w.r && verify j p.i w.i

def allInputs (m j : ℕ) (p : Panel) :=
  let q := data m
  verify j p.e q.e && p.v.test j q.v && p.u.test j q.u && p.g.test j q.g

theorem arg_eq (j : ℕ) (x y : ℝ) :
    arg (band j) x y = loc (time (band j) x y) := by
  rw [arg,loc,time,outer,Flax.tau]
  ring

theorem input_ok {p : Input} {w : ℕ}
    (hc : verify j p w = true) (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    |atTime w (time (band j) x y)-p.atPoint x y| ≤ 1/2^81 := by
  have hh := plane_sound (Laurel.pos j) hc hx hy
  rw [arg_eq,abs_sub_comm] at hh
  exact hh

theorem pair_ok {p : Pair} {w : Vector}
    (hc : p.test j w = true) (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖w.val (time (band j) x y)-p.val x y‖ ≤ 1/2^78 := by
  rw [Pair.test,Bool.and_eq_true] at hc
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im]
  exact (add_le_add (input_ok hc.1 hx hy) (input_ok hc.2 hx hy)).trans (by norm_num)

theorem checked_grid {p : Panel} (hc : allInputs m j p = true)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    Near (ideal m (time (band j) x y)) (p.val x y) := by
  simp only [allInputs,Bool.and_eq_true] at hc
  refine ⟨?_,pair_ok hc.1.1.2 hx hy,pair_ok hc.1.2 hx hy,pair_ok hc.2 hx hy⟩
  simp only [ideal,Panel.val,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (input_ok hc.1.1.1 hx hy).trans (by norm_num)

end
end VortexM2.Cassis
