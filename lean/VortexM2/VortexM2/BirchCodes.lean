import VortexM2.BirchData

open Filter Set
namespace VortexM2.Birch
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Stem (code rate poly evaluated coeff frequency unit)
open Bud (scalar scalar_ok)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

def full (m : ℕ) := if m = 2 then full2 else full3
def key (m : ℕ) := if m = 2 then compressed2 else compressed3

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 2048
set_option Elab.async false

theorem two_ok : verify Density.a2 full2 compressed2 = true := by decide +kernel
theorem three_ok : verify Density.a3 full3 compressed3 = true := by decide +kernel

theorem valid (m : ℕ) : Model (Bud.raw m) (full m) (key m) := by
  apply identify
  unfold full key Bud.raw
  split
  · exact two_ok
  · exact three_ok

def word (m i : ℕ) := (if m = 2 then slopes2 else slopes3).getD i 0
def approx (m i : ℕ) := evaluated (word m i) i

open Bud (width point base arg folded)

def difference (i : ℕ) :=
  Block.plus width (scalar (2*Stem.piCode)) ((point (coeff i)).scale (-1))

def residue (m i : ℕ) :=
  Block.plus width ((point (word m i)).scale (2*Stem.piCode*base^6*price))
    (((difference i).times (folded width base (arg i) 7 (key m))).scale (-1))

def test (m i : ℕ) := Block.test width 1537 (2^985) (residue m i)

end
end VortexM2.Birch
