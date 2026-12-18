import VortexM2.GinkgoAux300
import VortexM2.GinkgoWide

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

theorem n300r : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 3 0 tile300 aux300).r = true := by decide +kernel
theorem n300i : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 3 0 tile300 aux300).i = true := by decide +kernel
theorem m300r : Cedar.test (bits 8) (width 8) (slots 8) (2^122) (linkM 3 0 tile300 aux300).r = true := by decide +kernel
theorem m300i : Cedar.test (bits 8) (width 8) (slots 8) (2^122) (linkM 3 0 tile300 aux300).i = true := by decide +kernel
theorem f300r : Cedar.test (bits (idx 0)) (width (idx 0)) (slots (idx 0)) (2^(tol 0)) (middle 3 0 false aux300).r = true := by decide +kernel
theorem f300i : Cedar.test (bits (idx 0)) (width (idx 0)) (slots (idx 0)) (2^(tol 0)) (middle 3 0 false aux300).i = true := by decide +kernel
theorem g300r : Cedar.test (bits (idx 0)) (width (idx 0)) (slots (idx 0)) (2^254) (lower 3 0 false tile300 aux300).r = true := by decide +kernel
theorem g300i : Cedar.test (bits (idx 0)) (width (idx 0)) (slots (idx 0)) (2^254) (lower 3 0 false tile300 aux300).i = true := by decide +kernel

theorem fast300 : wide 3 0 false tile300 aux300 = true := by
  simp only [wide,tiny,Bool.and_eq_true]
  exact ⟨⟨⟨⟨n300r,n300i⟩,⟨m300r,m300i⟩⟩,⟨f300r,f300i⟩⟩,g300r,g300i⟩

end
end VortexM2.Ginkgo
