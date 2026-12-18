import VortexM2.SageSlice

open Filter Set
namespace VortexM2.Sage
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

def a₀ : ℤ := 1286903990679046724684741710683384
def b₀ : ℤ := -501438749428131579637579643617786
def c₀ : ℤ := 1238089034651609811171138251498299

theorem left : Near (Flax.coord (Flax.band 3) (Real.log (1/2))) a₀ := by
  have hh := Calyx.log2
  norm_num [Calyx.l2] at hh
  rw [Reed.half_log]
  constructor
  · norm_num [Flax.coord,Flax.band,Flax.band3]
    constructor <;> linarith only [hh.1,hh.2]
  · norm_num [point,a₀]
  norm_num [abs_le,point,a₀,Flax.coord,Flax.band,Flax.band3]
  constructor <;> linarith only [hh.1,hh.2]

theorem right : Near (Larch.param false (Real.log (1/2))) b₀ := by
  have hh := Calyx.log2
  norm_num [Calyx.l2] at hh
  rw [Reed.half_log]
  constructor
  · norm_num [Larch.param,Larch.base,Hazel.coord]
    constructor <;> linarith only [hh.1,hh.2]
  · norm_num [point,b₀]
  norm_num [abs_le,point,b₀,Larch.param,Larch.base,Hazel.coord]
  constructor <;> linarith only [hh.1,hh.2]

theorem upper : Near (Rowan.coord (Real.log 96)) c₀ := by
  have hh := Calyx.log96
  norm_num [Calyx.l96] at hh
  constructor
  · norm_num [Rowan.coord]
    constructor <;> linarith only [hh.1,hh.2]
  · norm_num [point,c₀]
  norm_num [abs_le,point,c₀,Rowan.coord]
  constructor <;> linarith only [hh.1,hh.2]

end
end VortexM2.Sage
