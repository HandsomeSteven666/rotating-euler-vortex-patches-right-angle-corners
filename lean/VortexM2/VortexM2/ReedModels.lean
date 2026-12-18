import VortexM2.ReedRecover
import VortexM2.ReedMass2
import VortexM2.ReedMass3
import VortexM2.ReedCheck200
import VortexM2.ReedCheck201
import VortexM2.ReedCheck210
import VortexM2.ReedCheck211
import VortexM2.ReedCheck220
import VortexM2.ReedCheck221
import VortexM2.ReedCheck230
import VortexM2.ReedCheck231
import VortexM2.ReedCheck300
import VortexM2.ReedCheck301
import VortexM2.ReedCheck310
import VortexM2.ReedCheck311
import VortexM2.ReedCheck320
import VortexM2.ReedCheck321
import VortexM2.ReedCheck330
import VortexM2.ReedCheck331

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
theorem pass200 : Pass 2 0 false tile200 := by
  have hv := Bool.and_eq_true_iff.mp bound200
  exact ⟨hv.1,hv.2,Bool.and_eq_true_iff.mpr ⟨a200r,a200i⟩,
    Bool.and_eq_true_iff.mpr ⟨b200r,b200i⟩⟩

theorem pass201 : Pass 2 0 true tile201 := by
  have hv := Bool.and_eq_true_iff.mp bound201
  exact ⟨hv.1,hv.2,Bool.and_eq_true_iff.mpr ⟨a201r,a201i⟩,
    Bool.and_eq_true_iff.mpr ⟨b201r,b201i⟩⟩

theorem pass210 : Pass 2 1 false tile210 := by
  have hv := Bool.and_eq_true_iff.mp bound210
  exact ⟨hv.1,hv.2,Bool.and_eq_true_iff.mpr ⟨a210r,a210i⟩,
    Bool.and_eq_true_iff.mpr ⟨b210r,b210i⟩⟩

theorem pass211 : Pass 2 1 true tile211 := by
  have hv := Bool.and_eq_true_iff.mp bound211
  exact ⟨hv.1,hv.2,Bool.and_eq_true_iff.mpr ⟨a211r,a211i⟩,
    Bool.and_eq_true_iff.mpr ⟨b211r,b211i⟩⟩

theorem pass220 : Pass 2 2 false tile220 := by
  have hv := Bool.and_eq_true_iff.mp bound220
  exact ⟨hv.1,hv.2,Bool.and_eq_true_iff.mpr ⟨a220r,a220i⟩,
    Bool.and_eq_true_iff.mpr ⟨b220r,b220i⟩⟩

theorem pass221 : Pass 2 2 true tile221 := by
  have hv := Bool.and_eq_true_iff.mp bound221
  exact ⟨hv.1,hv.2,Bool.and_eq_true_iff.mpr ⟨a221r,a221i⟩,
    Bool.and_eq_true_iff.mpr ⟨b221r,b221i⟩⟩

theorem pass230 : Pass 2 3 false tile230 := by
  have hv := Bool.and_eq_true_iff.mp bound230
  exact ⟨hv.1,hv.2,Bool.and_eq_true_iff.mpr ⟨a230r,a230i⟩,
    Bool.and_eq_true_iff.mpr ⟨b230r,b230i⟩⟩

theorem pass231 : Pass 2 3 true tile231 := by
  have hv := Bool.and_eq_true_iff.mp bound231
  exact ⟨hv.1,hv.2,Bool.and_eq_true_iff.mpr ⟨a231r,a231i⟩,
    Bool.and_eq_true_iff.mpr ⟨b231r,b231i⟩⟩

theorem pass300 : Pass 3 0 false tile300 := by
  have hv := Bool.and_eq_true_iff.mp bound300
  exact ⟨hv.1,hv.2,Bool.and_eq_true_iff.mpr ⟨a300r,a300i⟩,
    Bool.and_eq_true_iff.mpr ⟨b300r,b300i⟩⟩

theorem pass301 : Pass 3 0 true tile301 := by
  have hv := Bool.and_eq_true_iff.mp bound301
  exact ⟨hv.1,hv.2,Bool.and_eq_true_iff.mpr ⟨a301r,a301i⟩,
    Bool.and_eq_true_iff.mpr ⟨b301r,b301i⟩⟩

theorem pass310 : Pass 3 1 false tile310 := by
  have hv := Bool.and_eq_true_iff.mp bound310
  exact ⟨hv.1,hv.2,Bool.and_eq_true_iff.mpr ⟨a310r,a310i⟩,
    Bool.and_eq_true_iff.mpr ⟨b310r,b310i⟩⟩

theorem pass311 : Pass 3 1 true tile311 := by
  have hv := Bool.and_eq_true_iff.mp bound311
  exact ⟨hv.1,hv.2,Bool.and_eq_true_iff.mpr ⟨a311r,a311i⟩,
    Bool.and_eq_true_iff.mpr ⟨b311r,b311i⟩⟩

theorem pass320 : Pass 3 2 false tile320 := by
  have hv := Bool.and_eq_true_iff.mp bound320
  exact ⟨hv.1,hv.2,Bool.and_eq_true_iff.mpr ⟨a320r,a320i⟩,
    Bool.and_eq_true_iff.mpr ⟨b320r,b320i⟩⟩

theorem pass321 : Pass 3 2 true tile321 := by
  have hv := Bool.and_eq_true_iff.mp bound321
  exact ⟨hv.1,hv.2,Bool.and_eq_true_iff.mpr ⟨a321r,a321i⟩,
    Bool.and_eq_true_iff.mpr ⟨b321r,b321i⟩⟩

theorem pass330 : Pass 3 3 false tile330 := by
  have hv := Bool.and_eq_true_iff.mp bound330
  exact ⟨hv.1,hv.2,Bool.and_eq_true_iff.mpr ⟨a330r,a330i⟩,
    Bool.and_eq_true_iff.mpr ⟨b330r,b330i⟩⟩

theorem pass331 : Pass 3 3 true tile331 := by
  have hv := Bool.and_eq_true_iff.mp bound331
  exact ⟨hv.1,hv.2,Bool.and_eq_true_iff.mpr ⟨a331r,a331i⟩,
    Bool.and_eq_true_iff.mpr ⟨b331r,b331i⟩⟩

def data (m : ℕ) (j : ℕ) (p : Bool) : Tile :=
  match j with
  | 0 => if m = 2 then (if p then tile201 else tile200)
      else (if p then tile301 else tile300)
  | 1 => if m = 2 then (if p then tile211 else tile210)
      else (if p then tile311 else tile310)
  | 2 => if m = 2 then (if p then tile221 else tile220)
      else (if p then tile321 else tile320)
  | _ => if m = 2 then (if p then tile231 else tile230)
      else (if p then tile331 else tile330)

theorem passed (hm : m ∈ Icc 2 3) (hj : j < 4) (p : Bool) :
    Pass m j p (data m j p) := by
  have he : m = 2 ∨ m = 3 := by obtain ⟨_,_⟩ := hm;omega
  rcases he with rfl|rfl <;> interval_cases j <;> cases p
  · exact pass200
  · exact pass201
  · exact pass210
  · exact pass211
  · exact pass220
  · exact pass221
  · exact pass230
  · exact pass231
  · exact pass300
  · exact pass301
  · exact pass310
  · exact pass311
  · exact pass320
  · exact pass321
  · exact pass330
  · exact pass331

def packet (m j : ℕ) (y : ℝ) : Packet :=
  fun _ p => witness j (data m j p) y (Willow.shiftAt m p y)

theorem piece (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (hj : j < 4)
    (hl : Real.exp (Flax.lo (band j)) ≤ a) (hr : b ≤ Real.exp (Flax.hi (band j))) :
    Oak.Piece m F (Hazel.phase y) a b (packet m j y) := by
  intro u hu p
  have hn := (Real.exp_pos _).trans_le (hl.trans hu.1)
  have hv := (Real.le_log_iff_exp_le hn).mpr (hl.trans hu.1)
  have ht := (Real.log_le_iff_le_exp hn).mpr (hu.2.trans hr)
  have hb := (Flax.verified hj).1
  have hx := hb.inside ⟨hv,ht⟩
  have hh := sound hp hj (passed hp.order hj p) hx hy
  rw [Willow.phase_eq,Flax.step,hb.inverse,Real.exp_log hn] at hh
  exact hh

end
end VortexM2.Reed
