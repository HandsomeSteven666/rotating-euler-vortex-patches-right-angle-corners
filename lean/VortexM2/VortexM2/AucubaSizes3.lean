import VortexM2.LindenEnergy
import VortexM2.AucubaTiles3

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

theorem size300 : sized 0 tile300 = true := by decide +kernel
theorem size301 : sized 0 tile301 = true := by decide +kernel
theorem size310 : sized 1 tile310 = true := by decide +kernel
theorem size311 : sized 1 tile311 = true := by decide +kernel
theorem size320 : sized 2 tile320 = true := by decide +kernel
theorem size321 : sized 2 tile321 = true := by decide +kernel
theorem size330 : sized 3 tile330 = true := by decide +kernel
theorem size331 : sized 3 tile331 = true := by decide +kernel
theorem size340 : sized 4 tile340 = true := by decide +kernel
theorem size341 : sized 4 tile341 = true := by decide +kernel
theorem size350 : sized 5 tile350 = true := by decide +kernel
theorem size351 : sized 5 tile351 = true := by decide +kernel
theorem size360 : sized 6 tile360 = true := by decide +kernel
theorem size361 : sized 6 tile361 = true := by decide +kernel
theorem size370 : sized 7 tile370 = true := by decide +kernel
theorem size371 : sized 7 tile371 = true := by decide +kernel

end
end VortexM2.Aucuba
