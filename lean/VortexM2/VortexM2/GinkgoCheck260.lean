import VortexM2.GinkgoData2

open Set hiding prod
namespace VortexM2.Ginkgo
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

theorem a260r : test 6 (first 2 6 false tile260).r = true := by decide +kernel
theorem a260i : test 6 (first 2 6 false tile260).i = true := by decide +kernel
theorem b260r : secondTest 6 (second 2 6 false tile260).r = true := by decide +kernel
theorem b260i : secondTest 6 (second 2 6 false tile260).i = true := by decide +kernel

end
end VortexM2.Ginkgo
