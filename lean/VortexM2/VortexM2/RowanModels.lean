import VortexM2.RowanRecover
import VortexM2.RowanChecks20
import VortexM2.RowanChecks21
import VortexM2.RowanChecks30
import VortexM2.RowanChecks31

open Filter Set
namespace VortexM2.Rowan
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

open Willow (shiftAt angle_close shift_close small Close close same norm_slope norm_vector)
theorem pass20 : Pass 2 false tile20 := by
  have hh := Bool.and_eq_true_iff.mp ok20
  exact ⟨hh.1,hh.2,Bool.and_eq_true_iff.mpr ⟨a20r,a20i⟩,Bool.and_eq_true_iff.mpr ⟨b20r,b20i⟩⟩

theorem pass21 : Pass 2 true tile21 := by
  have hh := Bool.and_eq_true_iff.mp ok21
  exact ⟨hh.1,hh.2,Bool.and_eq_true_iff.mpr ⟨a21r,a21i⟩,Bool.and_eq_true_iff.mpr ⟨b21r,b21i⟩⟩

theorem pass30 : Pass 3 false tile30 := by
  have hh := Bool.and_eq_true_iff.mp ok30
  exact ⟨hh.1,hh.2,Bool.and_eq_true_iff.mpr ⟨a30r,a30i⟩,Bool.and_eq_true_iff.mpr ⟨b30r,b30i⟩⟩

theorem pass31 : Pass 3 true tile31 := by
  have hh := Bool.and_eq_true_iff.mp ok31
  exact ⟨hh.1,hh.2,Bool.and_eq_true_iff.mpr ⟨a31r,a31i⟩,Bool.and_eq_true_iff.mpr ⟨b31r,b31i⟩⟩



def data (m : ℕ) (p : Bool) := if m = 2 then (if p then tile21 else tile20)
  else if p then tile31 else tile30

theorem passed (hm : m ∈ Icc 2 3) (p : Bool) : Pass m p (data m p) := by
  have he : m = 2 ∨ m = 3 := by obtain ⟨_,_⟩ := hm;omega
  rcases he with rfl|rfl <;> cases p
  · exact pass20
  · exact pass21
  · exact pass30
  exact pass31

def packet (m : ℕ) (y : ℝ) : Packet :=
  fun _ p => witness (data m p) y (Willow.shiftAt m p y)

theorem piece (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Oak.Piece m F (Hazel.phase y) (Real.exp 2) 96 (packet m y) := by
  intro s hs p
  have hn := (Real.exp_pos _).trans_le hs.1
  have hl := (Real.le_log_iff_exp_le hn).mpr hs.1
  have hr : Real.log 96 ≤ 37/8 := Calyx.log96.2.trans (by norm_num [Calyx.l96])
  have hv := (Real.log_le_log hn hs.2).trans hr
  have hx := inside (t:=Real.log s) ⟨hl,hv⟩
  have he : step (coord (Real.log s)) = s := by rw [step,inverse,Real.exp_log hn]
  have hh := verify hp (passed hp.order p) hx hy (by rw [he];exact hs.2)
  rw [Willow.phase_eq,he] at hh
  exact hh

theorem chain (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Oak.Chain m F (Hazel.phase y) (Real.exp 2) 96 (packet m y) (packet m y) 0
      (Oak.loss (Real.exp 2) 96 Oak.tolerance) :=
  Oak.single hp (Elm.later (by decide : 8 ≤ 9) hy)
    ((by norm_num [Lime.start] : start ≤ 1).trans (Real.one_le_exp_iff.mpr (by norm_num)))
    (Larch.exp_bound.trans (by norm_num)) le_rfl (piece hp hy)

end
end VortexM2.Rowan
