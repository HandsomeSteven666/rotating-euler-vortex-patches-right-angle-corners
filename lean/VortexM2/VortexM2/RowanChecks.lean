import VortexM2.RowanData

open Set hiding prod
namespace VortexM2.Rowan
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

open Alder (value drift diagonal diagonal_ok grad grad_eq drift_ok transport project project_range)
set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem g2 : test slope2 (Frond.lift (Birch.word 2 9)) = true := by decide +kernel
theorem u2 : test real2 (Petal.entries (Petal.re 2 9)) = true := by decide +kernel
theorem v2 : test imag2 (Petal.entries (Petal.im 2 9)) = true := by decide +kernel
theorem g3 : test slope3 (Frond.lift (Birch.word 3 9)) = true := by decide +kernel
theorem u3 : test real3 (Petal.entries (Petal.re 3 9)) = true := by decide +kernel
theorem v3 : test imag3 (Petal.entries (Petal.im 3 9)) = true := by decide +kernel

end
end VortexM2.Rowan
