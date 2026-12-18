import VortexM2.AzaleaCodes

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

open Aralia (output total high_ok low_ok)
open Ilex (int_ok add_ok)

set_option exponentiation.threshold 4096

def goal (m : ℕ) := Frond.cheb field 63 (Graded.codes m 6)
def diff (m : ℕ) :=
  let raw := Block.plus field ((total m).re.scale (60*2^100)) (adjCode m)
  Block.plus field raw ((goal m).scale (-(60*2^636)))

def accept (m : ℕ) := Block.test field 1023 (2^669) (diff m)

theorem goal_ok (m : ℕ) : Exact field (goal m) (fun x => 2^85*table m 6 x) := by
  have h : (Graded.codes m 6).length ≤ 63+1 := Frond.length _ _
  apply (Frond.exact_cheb field h).congr
  intro y
  rw [Calyx.table_eq,Calyx.value]
  ring


theorem diff_ok (m : ℕ) :
    Exact field (diff m) (fun y => 60*2^721*(output m y+adj m y-table m 6 y)) := by
  have h := int_ok (add_ok (high_ok m false) (high_ok m true)) 8
  have hh := add_ok h (add_ok (low_ok m false) (low_ok m true))
  have hr := (hh.re.scale (60*2^100)).plus (adj_ok m)
  apply (hr.plus ((goal_ok m).scale (-(60*2^636)))).congr
  intro y
  norm_num [output,Complex.div_ofNat_re]
  ring

theorem compare (hc : accept m = true) (hy : y ∈ Icc (-1:ℝ) 1) :
    |output m y+adj m y-table m 6 y| ≤ 4/10^15 := by
  have h := (diff_ok m).bound hc hy
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<60*2^721)] at h
  push_cast at h
  linarith only [h]

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem accepted (hm : m ∈ Icc 2 3) : accept m = true := by
  obtain ⟨_,_⟩ := hm
  interval_cases m <;> decide +kernel

end
end VortexM2.Azalea
