import VortexM2.AzaleaData
import VortexM2.SorbusComplete

open Filter Set
namespace VortexM2.Azalea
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

open Prunus (tableAt atX)
open Petal (entries)
open Juniper (check)
open Density (mass)
open Calyx (arg value)
open Sorbus (site)
open Acacia (row atY)
variable {w u : ℕ}

def base : ℤ := 2*2^109-(Calyx.l96:ℤ)/2
def wide : ℤ := 5*2^109
def abscissa (y : ℝ) := Salix.loc (Sorbus.time (site y) 96)
def column (m n : ℕ) := (if m = 2 then basis2 else basis3).getD n 0
def source (m n : ℕ) := (tableAt m n).r
def one (u w : ℕ) :=
  check base wide (entries u) (row w) 120 1 &&
    decide (mass (entries u) ≤ 2*2^102)
def charts (m : ℕ) := (List.range 6).all fun n => one (source m n) (column m n)

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem accepted2 : charts 2 = true := by decide +kernel
theorem accepted3 : charts 3 = true := by decide +kernel

theorem valid (hm : m ∈ Icc 2 3) (hn : n ≤ 5) :
    one (source m n) (column m n) = true := by
  have ht : charts m = true := by
    obtain ⟨_,_⟩ := hm
    interval_cases m
    · exact accepted2
    exact accepted3
  exact List.all_eq_true.mp ht n (List.mem_range.mpr (by omega))

theorem aligned (hy : y ∈ Icc (-1:ℝ) 1) :
    abscissa y ∈ Icc (-1:ℝ) 1 ∧ arg base wide y ∈ Icc (-1:ℝ) 1 ∧
    |abscissa y-arg base wide y| ≤ 1/2^100 := by
  have h₁ := Calyx.log96.1
  have h₂ := Calyx.log96.2
  norm_num [Calyx.l96] at h₁ h₂
  rw [abscissa,Sorbus.time,Sorbus.outer]
  norm_num [arg,wide,base,Calyx.l96,Salix.loc,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith only [hy.1,hy.2,h₁,h₂]

theorem bound (hc : one u w = true) (hx : x ∈ Icc (-1:ℝ) 1) :
    |atX u x| ≤ 2 := by
  rw [one,Bool.and_eq_true,decide_eq_true_eq] at hc
  have h : (mass (entries u):ℝ) ≤ 2*2^102 := by exact_mod_cast hc.2
  have hh := Hemlock.sum_bound hx (entries u) 0
  rw [atX,Prunus.row,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2^102)]
  linarith only [hh,h]

theorem close (hc : one u w = true) (hy : y ∈ Icc (-1:ℝ) 1) :
    |atX u (abscissa y)-atY w y| ≤ 1/2^58 := by
  obtain ⟨hx,hv,he⟩ := aligned hy
  rw [one,Bool.and_eq_true,decide_eq_true_eq] at hc
  have h := Juniper.sound hc.1 hy
  rw [Int.cast_one,one_mul] at h
  have hm : (mass (entries u):ℝ) ≤ 2*2^102 := by exact_mod_cast hc.2
  have hl : 0+(entries u).length ≤ 77 := by simpa only [Nat.zero_add] using Frond.length 77 u
  have hg := (Calyx.terms_lip hx hv hl).trans
    (mul_le_mul hm (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 8192))
      (by positivity) (by positivity))
  rw [value,value,abs_le] at h
  rw [abs_le] at hg
  rw [atX,Prunus.row,atY,value,abs_le]
  constructor <;> linarith only [h.1,h.2,hg.1,hg.2]

end
end VortexM2.Azalea
