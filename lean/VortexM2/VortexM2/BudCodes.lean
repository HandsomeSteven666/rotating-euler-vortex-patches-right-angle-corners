import VortexM2.BudData

open Filter Set
namespace VortexM2.Bud
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

def key (m : ℕ) := if m = 2 then coeffs2 else coeffs3
def raw (m : ℕ) := if m = 2 then Density.a2 else Density.a3

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048

theorem two_ok : identity Density.a2 coeffs2 = true := by decide +kernel
theorem three_ok : identity Density.a3 coeffs3 = true := by decide +kernel

theorem identities (m : ℕ) : identity (raw m) (key m) = true := by
  unfold raw key
  split
  · exact two_ok
  · exact three_ok

theorem raw_source (m : ℕ) : Hol.source (raw m) = Sepal.source m := by
  unfold raw Sepal.source
  split <;> rfl

def width := 1280
def base := (2:ℤ)^121
def point (w : ℕ) := Frond.cheb width 64 (lift w)
def zl (i : ℕ) := Block.plus width (point (Sepal.word i)) (scalar (-(2^35)))
def row (i j : ℕ) := Graded.unpack 85 (angles.getD (6*i+j) 0)
def arg (i : ℕ) : ℕ → Block
  | 0 => Block.plus width ((zl i).scale 2) (scalar (-base))
  | j+1 => Frond.cheb width 84 (row i j)

def zCoord (i : ℕ) (x : ℝ) := poly (Sepal.word i) x - 1/2^86
def rotate (i : ℕ) : ℕ → ℝ → ℝ
  | 0, x => 2*zCoord i x-1
  | j+1, x => (terms 0 (row i j)).eval x/2^120

theorem point_ok (w : ℕ) : Exact width (point w) (fun x => 2^121*poly w x) := by
  apply (Frond.exact_cheb _ (D:=64) (Frond.length 65 w)).congr
  intro x
  rw [poly,lift]
  ring

theorem zl_ok (i : ℕ) : Exact width (zl i) (fun x => 2^121*zCoord i x) := by
  apply ((point_ok _).plus (scalar_ok _ _)).congr
  intro x
  rw [zCoord]
  push_cast
  ring

theorem arg_ok (i j : ℕ) : Exact width (arg i j) (fun x => (base:ℝ)*rotate i j x) := by
  cases j with
  | zero =>
    apply (((zl_ok _).scale 2).plus (scalar_ok _ (-base))).congr
    intro x
    rw [rotate,base]
    push_cast
    ring
  | succ j =>
    have hh : (row i j).length ≤ 85 := Frond.length _ _
    apply (Frond.exact_cheb _ (D:=84) hh).congr
    intro x
    rw [rotate,base]
    push_cast
    ring

end
end VortexM2.Bud
