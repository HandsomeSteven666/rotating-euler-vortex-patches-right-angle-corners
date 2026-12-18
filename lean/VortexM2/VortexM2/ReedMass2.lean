import VortexM2.ReedSizes
import VortexM2.ReedData2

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

theorem bound200 : bounded tile200 = true := by decide +kernel
theorem bound201 : bounded tile201 = true := by decide +kernel
theorem bound210 : bounded tile210 = true := by decide +kernel
theorem bound211 : bounded tile211 = true := by decide +kernel
theorem bound220 : bounded tile220 = true := by decide +kernel
theorem bound221 : bounded tile221 = true := by decide +kernel
theorem bound230 : bounded tile230 = true := by decide +kernel
theorem bound231 : bounded tile231 = true := by decide +kernel

end
end VortexM2.Reed
