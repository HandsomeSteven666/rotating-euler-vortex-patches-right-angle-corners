import VortexM2.GinkgoAux310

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

theorem n310r : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 3 1 tile310 aux310).r = true := by decide +kernel
theorem n310i : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 3 1 tile310 aux310).i = true := by decide +kernel
theorem m310r : Cedar.test (bits 8) (width 8) (slots 8) (2^121) (linkM 3 1 tile310 aux310).r = true := by decide +kernel
theorem m310i : Cedar.test (bits 8) (width 8) (slots 8) (2^121) (linkM 3 1 tile310 aux310).i = true := by decide +kernel
theorem f310r : Cedar.test (bits (idx 1)) (width (idx 1)) (slots (idx 1)) (2^(tol 1)) (middle 3 1 false aux310).r = true := by decide +kernel
theorem f310i : Cedar.test (bits (idx 1)) (width (idx 1)) (slots (idx 1)) (2^(tol 1)) (middle 3 1 false aux310).i = true := by decide +kernel
theorem g310r : Cedar.test (bits (idx 1)) (width (idx 1)) (slots (idx 1)) (2^254) (lower 3 1 false tile310 aux310).r = true := by decide +kernel
theorem g310i : Cedar.test (bits (idx 1)) (width (idx 1)) (slots (idx 1)) (2^254) (lower 3 1 false tile310 aux310).i = true := by decide +kernel

theorem fast310 : fast 3 1 false tile310 aux310 = true := by
  simp only [fast,tiny,Bool.and_eq_true]
  exact ⟨⟨⟨⟨n310r,n310i⟩,⟨m310r,m310i⟩⟩,⟨f310r,f310i⟩⟩,g310r,g310i⟩

end
end VortexM2.Ginkgo
