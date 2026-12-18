import VortexM2.RowanTiles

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

theorem ok30 : (Hazel.valid tile30.d && Hazel.valid tile30.h) = true := by decide +kernel
theorem a30r : testCode (first 3 false tile30).r = true := by decide +kernel
theorem a30i : testCode (first 3 false tile30).i = true := by decide +kernel
theorem b30r : testCode (second 3 false tile30).r = true := by decide +kernel
theorem b30i : testCode (second 3 false tile30).i = true := by decide +kernel

end
end VortexM2.Rowan
