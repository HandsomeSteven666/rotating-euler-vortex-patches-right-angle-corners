import VortexM2.ReedFaces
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

theorem tight300 : tight tile300.d = true := by decide +kernel
theorem tight301 : tight tile301.d = true := by decide +kernel
theorem tight330 : tight tile330.d = true := by decide +kernel
theorem tight331 : tight tile331.d = true := by decide +kernel

theorem match300 : aligned true tile300 tile310 = true := by decide +kernel
theorem match301 : aligned true tile301 tile311 = true := by decide +kernel
theorem match310 : aligned true tile310 tile320 = true := by decide +kernel
theorem match311 : aligned true tile311 tile321 = true := by decide +kernel
theorem match320 : aligned true tile320 tile330 = true := by decide +kernel
theorem match321 : aligned true tile321 tile331 = true := by decide +kernel

end
end VortexM2.Reed
