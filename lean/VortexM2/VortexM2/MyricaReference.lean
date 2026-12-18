import VortexM2.MyricaLift

open Filter Set
namespace VortexM2.Myrica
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
open Tamarix (pointX convertModel)
def chosen (m j : ℕ) :=
  if j = 0 then Cassis.data m else if j = 1 then convertModel (Tamarix.data m)
  else if j < 5 then convertModel (Salix.data m) else convertModel (data m)
def source (j w : ℕ) := if j = 0 then Petal.entries w else Salix.entries w
def positionAt (j : ℕ) (t : ℝ) :=
  if j = 0 then Cassis.loc t else if j = 1 then Tamarix.loc t else if j < 5 then Salix.loc t else loc t

def sample (j w : ℕ) (t : ℝ) := Calyx.value (source j w) 120 (positionAt j t)
def readPair (j : ℕ) (v : Cassis.Vector) (t : ℝ) : ℂ := ⟨sample j v.r t,sample j v.i t⟩
def reference (m j : ℕ) (t : ℝ) : State :=
  let q := chosen m j
  ⟨sample j q.e t,readPair j q.v t,readPair j q.u t,readPair j q.g t,0,0,0⟩


theorem ref_left (m : ℕ) (t : ℝ) : reference m 0 t = Cassis.ideal m t := rfl
theorem ref_one (m : ℕ) (t : ℝ) : reference m 1 t = Tamarix.ideal m t := rfl

theorem ref_mid (hj : 2 ≤ j) (hl : j < 5) (m : ℕ) (t : ℝ) :
    reference m j t = Salix.ideal m t := by
  simp only [reference,chosen,sample,readPair,positionAt,source,if_neg (by omega : j ≠ 0),
    if_neg (by omega : j ≠ 1),if_pos hl]
  rfl

theorem ref_end (hj : 5 ≤ j) (m : ℕ) (t : ℝ) :
    reference m j t = ideal m t := by
  simp only [reference,chosen,sample,readPair,positionAt,source,if_neg (by omega : j ≠ 0),
    if_neg (by omega : j ≠ 1),if_neg (not_lt.mpr hj)]
  rfl

def time (j : ℕ) (x y : ℝ) := outer y-Flax.tau (band j) x
def offsetX (j : ℕ) : ℤ :=
  if j = 0 then (-1256-(band j).mid)/2 else if j = 1 then 2*(-328-(band j).mid)
  else if j < 5 then 2*(-168-(band j).mid) else 4*(8-(band j).mid)
def spanX (j : ℕ) : ℤ :=
  if j = 0 then -(72+(band j).span)/2 else
    if j < 5 then -2*(72+(band j).span) else -4*(72+(band j).span)

theorem position_eq (j : ℕ) (x y : ℝ) :
    pointX (offsetX j) (spanX j) (-Alder.project (band j).span 72 x y) =
      positionAt j (time j x y) := by
  have hn : ((band j).span:ℝ)+72 ≠ 0 := by linarith only [Laurel.pos j]
  rcases lt_or_ge j 2 with hj|hj
  · interval_cases j <;>
      norm_num [positionAt,time,outer,Cassis.loc,Tamarix.loc,offsetX,spanX,band,Flax.band,
        Flax.tau,Flax.band0,Flax.band1,pointX,Alder.project] <;> ring
  simp only [pointX,offsetX,spanX,Alder.project,positionAt,time,outer,Flax.tau,
    if_neg (by omega : j ≠ 0),if_neg (by omega : j ≠ 1)]
  split <;> simp only [loc,Salix.loc] <;> push_cast <;> field_simp <;> ring

end
end VortexM2.Myrica
