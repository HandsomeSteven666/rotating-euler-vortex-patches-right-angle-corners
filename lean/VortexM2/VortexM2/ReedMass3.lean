import VortexM2.ReedSizes
import VortexM2.ReedData3

open Set hiding prod
namespace VortexM2.Reed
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

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem bound300 : bounded tile300 = true := by decide +kernel
theorem bound301 : bounded tile301 = true := by decide +kernel
theorem bound310 : bounded tile310 = true := by decide +kernel
theorem bound311 : bounded tile311 = true := by decide +kernel
theorem bound320 : bounded tile320 = true := by decide +kernel
theorem bound321 : bounded tile321 = true := by decide +kernel
theorem bound330 : bounded tile330 = true := by decide +kernel
theorem bound331 : bounded tile331 = true := by decide +kernel

end
end VortexM2.Reed
