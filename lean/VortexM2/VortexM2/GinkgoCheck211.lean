import VortexM2.GinkgoAux211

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

theorem n211r : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 2 1 tile211 aux211).r = true := by decide +kernel
theorem n211i : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 2 1 tile211 aux211).i = true := by decide +kernel
theorem m211r : Cedar.test (bits 8) (width 8) (slots 8) (2^121) (linkM 2 1 tile211 aux211).r = true := by decide +kernel
theorem m211i : Cedar.test (bits 8) (width 8) (slots 8) (2^121) (linkM 2 1 tile211 aux211).i = true := by decide +kernel
theorem f211r : Cedar.test (bits (idx 1)) (width (idx 1)) (slots (idx 1)) (2^(tol 1)) (middle 2 1 true aux211).r = true := by decide +kernel
theorem f211i : Cedar.test (bits (idx 1)) (width (idx 1)) (slots (idx 1)) (2^(tol 1)) (middle 2 1 true aux211).i = true := by decide +kernel
theorem g211r : Cedar.test (bits (idx 1)) (width (idx 1)) (slots (idx 1)) (2^254) (lower 2 1 true tile211 aux211).r = true := by decide +kernel
theorem g211i : Cedar.test (bits (idx 1)) (width (idx 1)) (slots (idx 1)) (2^254) (lower 2 1 true tile211 aux211).i = true := by decide +kernel

theorem fast211 : fast 2 1 true tile211 aux211 = true := by
  simp only [fast,tiny,Bool.and_eq_true]
  exact ⟨⟨⟨⟨n211r,n211i⟩,⟨m211r,m211i⟩⟩,⟨f211r,f211i⟩⟩,g211r,g211i⟩

end
end VortexM2.Ginkgo
