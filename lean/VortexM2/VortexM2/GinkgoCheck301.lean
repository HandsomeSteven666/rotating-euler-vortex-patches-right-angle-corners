import VortexM2.GinkgoAux301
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

theorem n301r : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 3 0 tile301 aux301).r = true := by decide +kernel
theorem n301i : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 3 0 tile301 aux301).i = true := by decide +kernel
theorem m301r : Cedar.test (bits 8) (width 8) (slots 8) (2^122) (linkM 3 0 tile301 aux301).r = true := by decide +kernel
theorem m301i : Cedar.test (bits 8) (width 8) (slots 8) (2^122) (linkM 3 0 tile301 aux301).i = true := by decide +kernel
theorem f301r : Cedar.test (bits (idx 0)) (width (idx 0)) (slots (idx 0)) (2^(tol 0)) (middle 3 0 true aux301).r = true := by decide +kernel
theorem f301i : Cedar.test (bits (idx 0)) (width (idx 0)) (slots (idx 0)) (2^(tol 0)) (middle 3 0 true aux301).i = true := by decide +kernel
theorem g301r : Cedar.test (bits (idx 0)) (width (idx 0)) (slots (idx 0)) (2^254) (lower 3 0 true tile301 aux301).r = true := by decide +kernel
theorem g301i : Cedar.test (bits (idx 0)) (width (idx 0)) (slots (idx 0)) (2^254) (lower 3 0 true tile301 aux301).i = true := by decide +kernel

theorem fast301 : wide 3 0 true tile301 aux301 = true := by
  simp only [wide,tiny,Bool.and_eq_true]
  exact ⟨⟨⟨⟨n301r,n301i⟩,⟨m301r,m301i⟩⟩,⟨f301r,f301i⟩⟩,g301r,g301i⟩

end
end VortexM2.Ginkgo
