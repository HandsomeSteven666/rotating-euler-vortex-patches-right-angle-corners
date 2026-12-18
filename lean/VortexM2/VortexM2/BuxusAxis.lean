import VortexM2.BuxusData

open Filter Set
namespace VortexM2.Buxus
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

open Myrica (site outer)
open Calyx (arg)
open Aster (topX)
open Frond (position_mem)

def index (j : ℕ) := if j < 6 then j else j-2
def cut (j : ℕ) : ℝ := if j < 6 then 96 else topX
def atZ (j : ℕ) (y : ℝ) := position (index j) (Sorbus.time (site y) (cut j))
def Fits (j : ℕ) (y : ℝ) := Laburnum.range (index j) (site y) (cut j)
def localY (j : ℕ) (y : ℝ) := if j = 5 then position 6 (outer y) else y

theorem time_eq (y : ℝ) : Sap.time (site y) = outer y := by
  rw [site,Sap.time,Grove.angle,Real.log_mul Real.pi_pos.ne' (Real.exp_pos _).ne',Real.log_exp]
  ring

theorem covered (hf : Fits j y) : atZ j y ∈ Icc (-1:ℝ) 1 := position_mem hf

theorem coordinate (_hf : Fits j y) :
    outer y = Frond.time (index j) (atZ j y)+Real.log (cut j) := by
  rw [atZ,Frond.time_eq,Sorbus.time,time_eq,sub_add_cancel]

theorem far (hf : Fits 5 y) (hy : y ∈ Icc (-1:ℝ) 1) :
    outer y ∈ Icc (knot 6) (knot 7) := by
  have he : 4 ≤ outer y-Real.log 96 := by
    have hh := hf.1
    norm_num [index,Sorbus.time,time_eq,cut,knot] at hh
    exact hh
  norm_num [knot]
  constructor <;> linarith only [he,Myrica.log96,(Myrica.outer_mem hy).2]

theorem inside (hy : y ∈ Icc (-1:ℝ) 1) (hf : Fits j y) :
    localY j y ∈ Icc (-1:ℝ) 1 := by
  rw [localY]
  split
  next he => subst j; exact position_mem (far hf hy)
  exact hy

def Aligned (a b : ℤ) (u z : ℝ) : Prop :=
  arg a b z ∈ Icc (-1:ℝ) 1 ∧ |u-arg a b z| ≤ 1/2^100

set_option maxHeartbeats 6000000
set_option exponentiation.threshold 8192

theorem along (hj : j < 8) (hy : y ∈ Icc (-1:ℝ) 1) (hf : Fits j y) :
    Aligned (chart j).a (chart j).b y (atZ j y) := by
  have hz := covered hf
  have he := coordinate hf
  generalize atZ j y = z at hz he ⊢
  have h₁ := Calyx.log96.1
  have h₂ := Calyx.log96.2
  norm_num [Calyx.l96] at h₁ h₂
  interval_cases j <;>
    norm_num [Aligned,chart,index,cut,topX,Real.log_exp,outer,Frond.time,Sap.span,knot,
      arg,abs_le] at he ⊢ <;>
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [he,h₁,h₂,hy.1,hy.2,hz.1,hz.2]

theorem along_local (hj : j < 8) (hy : y ∈ Icc (-1:ℝ) 1) (hf : Fits j y) :
    Aligned (chart j).c (chart j).d (localY j y) (atZ j y) := by
  by_cases h : j = 5
  · subst j
    have hz := covered hf
    have he := coordinate hf
    generalize atZ 5 y = z at hz he ⊢
    have h₁ := Calyx.log96.1
    have h₂ := Calyx.log96.2
    norm_num [Calyx.l96] at h₁ h₂
    norm_num [Aligned,chart,index,cut,localY,position,Frond.time,Sap.span,knot,
      arg,abs_le] at he ⊢
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [he,h₁,h₂,hz.1,hz.2]
  rw [localY,if_neg h]
  have hh := along hj hy hf
  interval_cases j <;> first | exact hh | contradiction

end
end VortexM2.Buxus
