import VortexM2.GinkgoAux200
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

theorem n200r : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 2 0 tile200 aux200).r = true := by decide +kernel
theorem n200i : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 2 0 tile200 aux200).i = true := by decide +kernel
theorem m200r : Cedar.test (bits 8) (width 8) (slots 8) (2^122) (linkM 2 0 tile200 aux200).r = true := by decide +kernel
theorem m200i : Cedar.test (bits 8) (width 8) (slots 8) (2^122) (linkM 2 0 tile200 aux200).i = true := by decide +kernel
theorem f200r : Cedar.test (bits (idx 0)) (width (idx 0)) (slots (idx 0)) (2^(tol 0)) (middle 2 0 false aux200).r = true := by decide +kernel
theorem f200i : Cedar.test (bits (idx 0)) (width (idx 0)) (slots (idx 0)) (2^(tol 0)) (middle 2 0 false aux200).i = true := by decide +kernel
theorem g200r : Cedar.test (bits (idx 0)) (width (idx 0)) (slots (idx 0)) (2^254) (lower 2 0 false tile200 aux200).r = true := by decide +kernel
theorem g200i : Cedar.test (bits (idx 0)) (width (idx 0)) (slots (idx 0)) (2^254) (lower 2 0 false tile200 aux200).i = true := by decide +kernel

theorem fast200 : wide 2 0 false tile200 aux200 = true := by
  simp only [wide,tiny,Bool.and_eq_true]
  exact ⟨⟨⟨⟨n200r,n200i⟩,⟨m200r,m200i⟩⟩,⟨f200r,f200i⟩⟩,g200r,g200i⟩

end
end VortexM2.Ginkgo
