import VortexM2.TamarixLift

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

def adapt (q : Salix.Vector) : Cassis.Vector := ⟨q.r,q.i⟩
def convertModel (q : Salix.Model) : Cassis.Model :=
  ⟨q.e,adapt q.v,q.s,adapt q.u,adapt q.g⟩
def chosen (m j : ℕ) :=
  if j < 2 then Cassis.data m else if j < 5 then convertModel (data m)
  else convertModel (Salix.data m)
def source (j w : ℕ) := if j < 2 then Petal.entries w else Salix.entries w
def positionAt (j : ℕ) (t : ℝ) :=
  if j < 2 then Cassis.loc t else if j < 5 then loc t else Salix.loc t

def sample (j w : ℕ) (t : ℝ) := Calyx.value (source j w) 120 (positionAt j t)
def readPair (j : ℕ) (v : Cassis.Vector) (t : ℝ) : ℂ := ⟨sample j v.r t,sample j v.i t⟩
def reference (m j : ℕ) (t : ℝ) : State :=
  let q := chosen m j
  ⟨sample j q.e t,readPair j q.v t,readPair j q.u t,readPair j q.g t,0,0,0⟩

theorem ref_left (hj : j < 2) (m : ℕ) (t : ℝ) :
    reference m j t = Cassis.ideal m t := by
  simp only [reference,chosen,sample,readPair,positionAt,source,if_pos hj]
  rfl

theorem ref_mid (hj : 2 ≤ j) (hl : j < 5) (m : ℕ) (t : ℝ) :
    reference m j t = ideal m t := by
  simp only [reference,chosen,sample,readPair,positionAt,source,if_neg (not_lt.mpr hj),if_pos hl]
  rfl

theorem ref_end (hj : 5 ≤ j) (m : ℕ) (t : ℝ) :
    reference m j t = Salix.ideal m t := by
  simp only [reference,chosen,sample,readPair,positionAt,source,if_neg (not_lt.mpr hj),
    if_neg (by omega : ¬j < 2)]
  rfl

def time (j : ℕ) (x y : ℝ) := 14+5*y-Flax.tau (band j) x
def offsetX (j : ℕ) : ℤ :=
  if j < 2 then (-1024-(band j).mid)/2 else
    2*((if j < 5 then -96 else 64)-(band j).mid)
def spanX (j : ℕ) : ℤ :=
  if j < 2 then -(160+(band j).span)/2 else -2*(160+(band j).span)

theorem position_eq (j : ℕ) (x y : ℝ) :
    pointX (offsetX j) (spanX j) (-Alder.project (band j).span 160 x y) =
      positionAt j (time j x y) := by
  have hn : ((band j).span:ℝ)+160 ≠ 0 := by linarith only [Laurel.pos j]
  by_cases hj : j < 2
  · interval_cases j <;>
      norm_num [positionAt,time,Cassis.loc,offsetX,spanX,band,Flax.band,Flax.tau,Flax.band0,
        Flax.band1,pointX,Alder.project] <;> ring
  simp only [pointX,offsetX,spanX,Alder.project,positionAt,time,Flax.tau,if_neg hj]
  split <;> simp only [loc,Salix.loc] <;> push_cast <;> field_simp <;> ring

end
end VortexM2.Tamarix
