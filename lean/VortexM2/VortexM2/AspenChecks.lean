import VortexM2.AspenData

open Filter Set
namespace VortexM2.Aspen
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

def height (m : ℕ) := if m = 2 then height2 else height3
def gradient (m : ℕ) := if m = 2 then gradient2 else gradient3

def target (m : ℕ) :=
  Block.plus width ((power 98).scale (10^31)) ((transform (Bud.raw m)).scale (-1))

def grad (m : ℕ) := scale.times (transform (Birch.full m))

def residual (p : Poly) (r : ℤ) (b : Block) :=
  Block.plus width (((power 98).times (Frond.cheb width 64 p)).scale r) (b.scale (-(2^201)))

def check (p : Poly) (r : ℤ) (b : Block) :=
  decide (p.length ≤ 65) && decide (Density.mass p ≤ 2*2^200) &&
    Block.test width 325 (2^890) (residual p r b)

def inputs (m : ℕ) := decide ((Bud.raw m).length ≤ 98) && decide ((Birch.full m).length ≤ 98)
def qTest (m : ℕ) := check (height m) (10^31) (target m)
def gTest (m : ℕ) := check (gradient m) Birch.price (grad m)

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 2048
set_option Elab.async false

theorem i2 : inputs 2 = true := by decide +kernel
theorem i3 : inputs 3 = true := by decide +kernel
theorem q2 : qTest 2 = true := by decide +kernel
theorem g2 : gTest 2 = true := by decide +kernel
theorem q3 : qTest 3 = true := by decide +kernel
theorem g3 : gTest 3 = true := by decide +kernel

theorem tested (hm : m ∈ Icc 2 3) : inputs m = true ∧ qTest m = true ∧ gTest m = true := by
  have hh : m = 2 ∨ m = 3 := by obtain ⟨_,_⟩ := hm; omega
  rcases hh with rfl|rfl
  · exact ⟨i2,q2,g2⟩
  · exact ⟨i3,q3,g3⟩

end
end VortexM2.Aspen
