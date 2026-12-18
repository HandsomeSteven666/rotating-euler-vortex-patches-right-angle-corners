import VortexM2.GinkgoAux240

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

theorem n240r : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 2 4 tile240 aux240).r = true := by decide +kernel
theorem n240i : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 2 4 tile240 aux240).i = true := by decide +kernel
theorem m240r : Cedar.test (bits 8) (width 8) (slots 8) (2^121) (linkM 2 4 tile240 aux240).r = true := by decide +kernel
theorem m240i : Cedar.test (bits 8) (width 8) (slots 8) (2^121) (linkM 2 4 tile240 aux240).i = true := by decide +kernel
theorem f240r : Cedar.test (bits (idx 4)) (width (idx 4)) (slots (idx 4)) (2^(tol 4)) (middle 2 4 false aux240).r = true := by decide +kernel
theorem f240i : Cedar.test (bits (idx 4)) (width (idx 4)) (slots (idx 4)) (2^(tol 4)) (middle 2 4 false aux240).i = true := by decide +kernel
theorem g240r : Cedar.test (bits (idx 4)) (width (idx 4)) (slots (idx 4)) (2^254) (lower 2 4 false tile240 aux240).r = true := by decide +kernel
theorem g240i : Cedar.test (bits (idx 4)) (width (idx 4)) (slots (idx 4)) (2^254) (lower 2 4 false tile240 aux240).i = true := by decide +kernel

theorem fast240 : fast 2 4 false tile240 aux240 = true := by
  simp only [fast,tiny,Bool.and_eq_true]
  exact ⟨⟨⟨⟨n240r,n240i⟩,⟨m240r,m240i⟩⟩,⟨f240r,f240i⟩⟩,g240r,g240i⟩

end
end VortexM2.Ginkgo
