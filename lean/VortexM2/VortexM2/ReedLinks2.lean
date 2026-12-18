import VortexM2.ReedFaces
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

theorem tight200 : tight tile200.d = true := by decide +kernel
theorem tight201 : tight tile201.d = true := by decide +kernel
theorem tight230 : tight tile230.d = true := by decide +kernel
theorem tight231 : tight tile231.d = true := by decide +kernel

theorem match200 : aligned true tile200 tile210 = true := by decide +kernel
theorem match201 : aligned true tile201 tile211 = true := by decide +kernel
theorem match210 : aligned true tile210 tile220 = true := by decide +kernel
theorem match211 : aligned true tile211 tile221 = true := by decide +kernel
theorem match220 : aligned true tile220 tile230 = true := by decide +kernel
theorem match221 : aligned true tile221 tile231 = true := by decide +kernel

end
end VortexM2.Reed
