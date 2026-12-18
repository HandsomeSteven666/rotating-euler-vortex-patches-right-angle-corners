import VortexM2.TamarixReference
import VortexM2.LindenChecks

open Filter Set
namespace VortexM2.Tamarix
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
open Cassis (Panel Input Near)
open Linden (Plan Width)

def verify (j : ℕ) (p : Input) (w l : ℕ) :=
  plane (band j) p (offsetX j) (spanX j) (source j w) && Linden.test p l

def pairTest (j : ℕ) (p : Cassis.Pair) (v : Cassis.Vector) (l : Width) :=
  verify j p.r v.r l.r && verify j p.i v.i l.i

def allInputs (m j : ℕ) (p : Panel) (c : Plan) :=
  let q := chosen m j
  verify j p.e q.e c.e && pairTest j p.v q.v c.v &&
    pairTest j p.u q.u c.u && pairTest j p.g q.g c.g

theorem input_ok {p : Input} {w l : ℕ}
    (hc : verify j p w l = true) (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    |sample j w (time j x y)-Linden.scalar p l x y| ≤ 1/2^79 := by
  rw [verify,Bool.and_eq_true] at hc
  have hh := plane_sound (Laurel.pos j) hc.1 hx hy
  rw [position_eq,abs_sub_comm] at hh
  exact (abs_sub_le _ _ _).trans
    ((add_le_add hh (Linden.omitted hc.2 hx hy)).trans (by norm_num))

theorem pair_ok {p : Cassis.Pair} {v : Cassis.Vector} {c : Width}
    (hc : pairTest j p v c = true) (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖readPair j v (time j x y)-Linden.pair p c x y‖ ≤ 1/2^78 := by
  rw [pairTest,Bool.and_eq_true] at hc
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im]
  exact (add_le_add (input_ok hc.1 hx hy) (input_ok hc.2 hx hy)).trans (by norm_num)

theorem checked_grid {p : Panel} {c : Plan} (hc : allInputs m j p c = true)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    Near (reference m j (time j x y)) (Linden.state p c x y) := by
  simp only [allInputs,Bool.and_eq_true] at hc
  refine ⟨?_,pair_ok hc.1.1.2 hx hy,pair_ok hc.1.2 hx hy,pair_ok hc.2 hx hy⟩
  simp only [reference,Linden.state,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (input_ok hc.1.1.1 hx hy).trans (by norm_num)

end
end VortexM2.Tamarix
