import VortexM2.LarchRecover
import VortexM2.LarchChecks200
import VortexM2.LarchChecks201
import VortexM2.LarchChecks210
import VortexM2.LarchChecks211
import VortexM2.LarchChecks300
import VortexM2.LarchChecks301
import VortexM2.LarchChecks310
import VortexM2.LarchChecks311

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
theorem pass200 : Pass 2 false false tile200 := by
  have hh := Bool.and_eq_true_iff.mp ok200
  exact ⟨hh.1,hh.2,Bool.and_eq_true_iff.mpr ⟨a200r,a200i⟩,Bool.and_eq_true_iff.mpr ⟨b200r,b200i⟩⟩

theorem pass201 : Pass 2 false true tile201 := by
  have hh := Bool.and_eq_true_iff.mp ok201
  exact ⟨hh.1,hh.2,Bool.and_eq_true_iff.mpr ⟨a201r,a201i⟩,Bool.and_eq_true_iff.mpr ⟨b201r,b201i⟩⟩

theorem pass210 : Pass 2 true false tile210 := by
  have hh := Bool.and_eq_true_iff.mp ok210
  exact ⟨hh.1,hh.2,Bool.and_eq_true_iff.mpr ⟨a210r,a210i⟩,Bool.and_eq_true_iff.mpr ⟨b210r,b210i⟩⟩

theorem pass211 : Pass 2 true true tile211 := by
  have hh := Bool.and_eq_true_iff.mp ok211
  exact ⟨hh.1,hh.2,Bool.and_eq_true_iff.mpr ⟨a211r,a211i⟩,Bool.and_eq_true_iff.mpr ⟨b211r,b211i⟩⟩

theorem pass300 : Pass 3 false false tile300 := by
  have hh := Bool.and_eq_true_iff.mp ok300
  exact ⟨hh.1,hh.2,Bool.and_eq_true_iff.mpr ⟨a300r,a300i⟩,Bool.and_eq_true_iff.mpr ⟨b300r,b300i⟩⟩

theorem pass301 : Pass 3 false true tile301 := by
  have hh := Bool.and_eq_true_iff.mp ok301
  exact ⟨hh.1,hh.2,Bool.and_eq_true_iff.mpr ⟨a301r,a301i⟩,Bool.and_eq_true_iff.mpr ⟨b301r,b301i⟩⟩

theorem pass310 : Pass 3 true false tile310 := by
  have hh := Bool.and_eq_true_iff.mp ok310
  exact ⟨hh.1,hh.2,Bool.and_eq_true_iff.mpr ⟨a310r,a310i⟩,Bool.and_eq_true_iff.mpr ⟨b310r,b310i⟩⟩

theorem pass311 : Pass 3 true true tile311 := by
  have hh := Bool.and_eq_true_iff.mp ok311
  exact ⟨hh.1,hh.2,Bool.and_eq_true_iff.mpr ⟨a311r,a311i⟩,Bool.and_eq_true_iff.mpr ⟨b311r,b311i⟩⟩

def data (m : ℕ) (b p : Bool) :=
  if m = 2 then
    if b then (if p then tile211 else tile210) else (if p then tile201 else tile200)
  else if b then (if p then tile311 else tile310) else (if p then tile301 else tile300)

theorem passed (hm : m ∈ Icc 2 3) (b p : Bool) : Pass m b p (data m b p) := by
  have he : m = 2 ∨ m = 3 := by obtain ⟨_,_⟩ := hm;omega
  rcases he with rfl|rfl <;> cases b <;> cases p
  · exact pass200
  · exact pass201
  · exact pass210
  · exact pass211
  · exact pass300
  · exact pass301
  · exact pass310
  · exact pass311

def packet (m : ℕ) (b : Bool) (y : ℝ) : Packet :=
  fun _ p => witness b (data m b p) y (shiftAt m p y)

theorem piece (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (side : Bool) {l r : ℝ}
    (hl : Real.exp (base side) ≤ l) (hr : r ≤ Real.exp (base side+1)) :
    Oak.Piece m F (Hazel.phase y) l r (packet m side y) := by
  intro s hs p
  have hn := (Real.exp_pos _).trans_le (hl.trans hs.1)
  have hv := (Real.le_log_iff_exp_le hn).mpr (hl.trans hs.1)
  have ht := (Real.log_le_iff_le_exp hn).mpr (hs.2.trans hr)
  let x := param side (Real.log s)
  have hx : x ∈ Icc (-1:ℝ) 1 := by
    unfold x param Hazel.coord
    constructor <;> linarith only [hv,ht]
  have hh := recover_check hp (passed hp.order side p) hx hy
  rw [Willow.phase_eq,step,show tau side x = Real.log s by
    unfold tau Alder.inner x param Hazel.coord;ring,Real.exp_log hn] at hh
  exact hh

theorem left (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Oak.Piece m F (Hazel.phase y) (1/2) 1 (packet m false y) := by
  apply piece hp hy
  · rw [base,if_neg (by decide),Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.exp_one_gt_d9])
  norm_num [base]

theorem right (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Oak.Piece m F (Hazel.phase y) (Real.exp 1) (Real.exp 2) (packet m true y) :=
  piece hp hy true le_rfl (by norm_num [base])

end
end VortexM2.Larch
