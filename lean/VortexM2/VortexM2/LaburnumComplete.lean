import VortexM2.LaburnumLow

open Filter Set
namespace VortexM2.Laburnum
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

open Sorbus (time layer)
open Cotinus (window)

theorem span (hi : i ∈ Icc 3 5) (hy : y ∈ Icc (-1:ℝ) 1) :
    Sap.time (Limit.angle (place i y)) ∈ Icc (Real.log 96) 9 := by
  rw [Aspen.time_angle]
  have hh := PanelTrace.locate_range (a:=Graded.windows.edge i) (Graded.windows.step i) hy
  have hl : 1+Real.log 96 ≤ place i y := (Graded.edge_order hi.1).trans hh.1
  have hr : place i y ≤ 10 := by
    have he : Graded.edge (i+1) ≤ 10 :=
      Graded.edge_order (show i+1 ≤ 6 by have := hi.2;omega)
    exact hh.2.trans ((show Graded.edge i+(Graded.edge (i+1)-Graded.edge i) = Graded.edge (i+1)
      by ring).le.trans he)
  constructor <;> linarith only [hl,hr]

theorem reach (ht : Sap.time d ∈ Icc (Real.log 96) 9) :
    range 8 d start ∧ ∃ j < 6, range j d 96 := by
  constructor
  · have he : Real.log start = -56*Real.log 2 := by
      rw [Lime.start,Real.log_div (by norm_num) (by norm_num),Real.log_one,Real.log_pow]
      push_cast
      ring
    rw [range,time,he]
    norm_num [knot]
    constructor <;> linarith only [ht.1,ht.2,Graded.ninety_six.1,
      Real.log_two_lt_d9,Real.log_two_gt_d9]
  apply Aspen.locate (by decide)
  rw [time,show knot 6 = 8 by norm_num [knot]]
  constructor <;> linarith only [ht.1,ht.2,Graded.ninety_six.1]

theorem other (hp : Profile m F M) (hd : window d) (ht : Sap.time d ∈ Icc (Real.log 96) 9)
    (hj : j < 6) (hr : range j d 96) :
    Track (layer m F d) start 96 (primitive m F d j 96) (4/10^15) := by
  have hl := (reach ht).1
  have hh := track hp hd (show j ≤ 8 by omega) (by decide) le_rfl le_rfl
    (by norm_num [Lime.start]) hl hr
  apply hh.round
  rw [sub_right_comm,sub_self,zero_sub,abs_neg]
  have h := discard hp hd hl
  unfold Lime.start at h ⊢
  linarith only [h]

theorem nonmain (hp : Profile m F M) (hi : i ∈ Icc 3 5) (hy : y ∈ Icc (-1:ℝ) 1) :
    let d := Limit.angle (place i y)
    ∃ j < 6, range j d 96 ∧ Track (layer m F d) start 96 (primitive m F d j 96) (4/10^15) := by
  obtain ⟨j,hj,hr⟩ := (reach (span hi hy)).2
  exact ⟨j,hj,hr,other hp (Cotinus.later hi.1 hy) (span hi hy) hj hr⟩

theorem complete (hp : Profile m F M) (hi : i ∈ Icc 3 5) (hy : y ∈ Icc (-1:ℝ) 1)
    (ht : Track (main m F (Limit.angle (place i y))) start 96 s (55/10^14))
    (hc : ∀ j < 6, range j (Limit.angle (place i y)) 96 →
      |s+primitive m F (Limit.angle (place i y)) j 96-table m i y| ≤ 23/10^14) :
    let d := Limit.angle (place i y)
    Track (ray m F d) start (ceiling d) (table m i y) (79/10^14) := by
  dsimp only
  rw [(Cotinus.later hi.1 hy).full.ceiling_eq]
  obtain ⟨j,hj,hr,hs⟩ := nonmain hp hi hy
  have h := Sorbus.attach (G:=ray m F (Limit.angle (place i y))) ht hs
  apply h.round
  linarith only [hc j hj hr]

end
end VortexM2.Laburnum
