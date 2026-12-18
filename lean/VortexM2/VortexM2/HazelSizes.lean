import VortexM2.HazelCheck20
import VortexM2.HazelCheck21
import VortexM2.HazelCheck30
import VortexM2.HazelCheck31
import VortexM2.HazelField

open Set hiding prod
namespace VortexM2.Hazel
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

theorem small20 : (valid tile20.d && valid tile20.h) = true := by decide +kernel
theorem small21 : (valid tile21.d && valid tile21.h) = true := by decide +kernel
theorem small30 : (valid tile30.d && valid tile30.h) = true := by decide +kernel
theorem small31 : (valid tile31.d && valid tile31.h) = true := by decide +kernel

end
end VortexM2.Hazel
