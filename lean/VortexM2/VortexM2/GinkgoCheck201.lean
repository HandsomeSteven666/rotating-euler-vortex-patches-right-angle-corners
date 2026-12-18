import VortexM2.GinkgoAux201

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

theorem n201r : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 2 0 tile201 aux201).r = true := by decide +kernel
theorem n201i : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 2 0 tile201 aux201).i = true := by decide +kernel
theorem m201r : Cedar.test (bits 8) (width 8) (slots 8) (2^121) (linkM 2 0 tile201 aux201).r = true := by decide +kernel
theorem m201i : Cedar.test (bits 8) (width 8) (slots 8) (2^121) (linkM 2 0 tile201 aux201).i = true := by decide +kernel
theorem f201r : Cedar.test (bits (idx 0)) (width (idx 0)) (slots (idx 0)) (2^(tol 0)) (middle 2 0 true aux201).r = true := by decide +kernel
theorem f201i : Cedar.test (bits (idx 0)) (width (idx 0)) (slots (idx 0)) (2^(tol 0)) (middle 2 0 true aux201).i = true := by decide +kernel
theorem g201r : Cedar.test (bits (idx 0)) (width (idx 0)) (slots (idx 0)) (2^254) (lower 2 0 true tile201 aux201).r = true := by decide +kernel
theorem g201i : Cedar.test (bits (idx 0)) (width (idx 0)) (slots (idx 0)) (2^254) (lower 2 0 true tile201 aux201).i = true := by decide +kernel

theorem fast201 : fast 2 0 true tile201 aux201 = true := by
  simp only [fast,tiny,Bool.and_eq_true]
  exact ⟨⟨⟨⟨n201r,n201i⟩,⟨m201r,m201i⟩⟩,⟨f201r,f201i⟩⟩,g201r,g201i⟩

end
end VortexM2.Ginkgo
