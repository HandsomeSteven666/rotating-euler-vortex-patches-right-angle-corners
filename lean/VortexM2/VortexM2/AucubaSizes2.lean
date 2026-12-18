import VortexM2.LindenEnergy
import VortexM2.AucubaTiles2

open Set hiding prod
namespace VortexM2.Aucuba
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

open Linden (sized)

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem size200 : sized 0 tile200 = true := by decide +kernel
theorem size201 : sized 0 tile201 = true := by decide +kernel
theorem size210 : sized 1 tile210 = true := by decide +kernel
theorem size211 : sized 1 tile211 = true := by decide +kernel
theorem size220 : sized 2 tile220 = true := by decide +kernel
theorem size221 : sized 2 tile221 = true := by decide +kernel
theorem size230 : sized 3 tile230 = true := by decide +kernel
theorem size231 : sized 3 tile231 = true := by decide +kernel
theorem size240 : sized 4 tile240 = true := by decide +kernel
theorem size241 : sized 4 tile241 = true := by decide +kernel
theorem size250 : sized 5 tile250 = true := by decide +kernel
theorem size251 : sized 5 tile251 = true := by decide +kernel
theorem size260 : sized 6 tile260 = true := by decide +kernel
theorem size261 : sized 6 tile261 = true := by decide +kernel
theorem size270 : sized 7 tile270 = true := by decide +kernel
theorem size271 : sized 7 tile271 = true := by decide +kernel

end
end VortexM2.Aucuba
