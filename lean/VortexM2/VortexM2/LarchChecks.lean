import VortexM2.LarchData

open Set hiding prod
namespace VortexM2.Larch
noncomputable section
open Sector
open Wall (Poly add mul)
open Density (mass prod)
open Mask (pack)
open Frond (delay bump Circle)
open Cedar (Grid Block row load Exact shape sheet select)
open Sap (terms)
open scoped ComplexConjugate
variable {w k n m i j a b r s u v D E : ℕ} {p q : Poly}
variable {x y t a₀ b₀ h l ε δ : ℝ} {v₀ : Grid} {Z W X Y : ℂ}

open Alder (Input outer inner project)
variable {side : Bool}
set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem g20 : test false slope20 (Frond.lift (Birch.word 2 9)) = true := by decide +kernel
theorem u20 : test false real20 (Petal.entries (Petal.re 2 9)) = true := by decide +kernel
theorem v20 : test false imag20 (Petal.entries (Petal.im 2 9)) = true := by decide +kernel
theorem g30 : test false slope30 (Frond.lift (Birch.word 3 9)) = true := by decide +kernel
theorem u30 : test false real30 (Petal.entries (Petal.re 3 9)) = true := by decide +kernel
theorem v30 : test false imag30 (Petal.entries (Petal.im 3 9)) = true := by decide +kernel


theorem g21 : test true slope21 (Frond.lift (Birch.word 2 9)) = true := by decide +kernel
theorem u21 : test true real21 (Petal.entries (Petal.re 2 9)) = true := by decide +kernel
theorem v21 : test true imag21 (Petal.entries (Petal.im 2 9)) = true := by decide +kernel
theorem g31 : test true slope31 (Frond.lift (Birch.word 3 9)) = true := by decide +kernel
theorem u31 : test true real31 (Petal.entries (Petal.re 3 9)) = true := by decide +kernel
theorem v31 : test true imag31 (Petal.entries (Petal.im 3 9)) = true := by decide +kernel

end
end VortexM2.Larch
