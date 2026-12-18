import VortexM2.BirchCodes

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

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 2048
set_option Elab.async false

theorem c20 : test 2 0 = true := by decide +kernel
theorem c21 : test 2 1 = true := by decide +kernel
theorem c22 : test 2 2 = true := by decide +kernel
theorem c23 : test 2 3 = true := by decide +kernel
theorem c24 : test 2 4 = true := by decide +kernel
theorem c25 : test 2 5 = true := by decide +kernel
theorem c26 : test 2 6 = true := by decide +kernel
theorem c27 : test 2 7 = true := by decide +kernel
theorem c28 : test 2 8 = true := by decide +kernel
theorem c29 : test 2 9 = true := by decide +kernel

theorem c30 : test 3 0 = true := by decide +kernel
theorem c31 : test 3 1 = true := by decide +kernel
theorem c32 : test 3 2 = true := by decide +kernel
theorem c33 : test 3 3 = true := by decide +kernel
theorem c34 : test 3 4 = true := by decide +kernel
theorem c35 : test 3 5 = true := by decide +kernel
theorem c36 : test 3 6 = true := by decide +kernel
theorem c37 : test 3 7 = true := by decide +kernel
theorem c38 : test 3 8 = true := by decide +kernel
theorem c39 : test 3 9 = true := by decide +kernel

theorem tested (hm : m ∈ Icc 2 3) (hi : i < 10) : test m i = true := by
  have hh : m = 2 ∨ m = 3 := by obtain ⟨_,_⟩ := hm; omega
  rcases hh with rfl|rfl <;> interval_cases i
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29
  · exact c30
  · exact c31
  · exact c32
  · exact c33
  · exact c34
  · exact c35
  · exact c36
  · exact c37
  · exact c38
  · exact c39

end
end VortexM2.Birch
