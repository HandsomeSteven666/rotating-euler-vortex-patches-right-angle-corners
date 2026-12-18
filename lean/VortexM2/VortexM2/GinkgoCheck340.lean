import VortexM2.GinkgoAux340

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

theorem n340r : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 3 4 tile340 aux340).r = true := by decide +kernel
theorem n340i : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 3 4 tile340 aux340).i = true := by decide +kernel
theorem m340r : Cedar.test (bits 8) (width 8) (slots 8) (2^121) (linkM 3 4 tile340 aux340).r = true := by decide +kernel
theorem m340i : Cedar.test (bits 8) (width 8) (slots 8) (2^121) (linkM 3 4 tile340 aux340).i = true := by decide +kernel
theorem f340r : Cedar.test (bits (idx 4)) (width (idx 4)) (slots (idx 4)) (2^(tol 4)) (middle 3 4 false aux340).r = true := by decide +kernel
theorem f340i : Cedar.test (bits (idx 4)) (width (idx 4)) (slots (idx 4)) (2^(tol 4)) (middle 3 4 false aux340).i = true := by decide +kernel
theorem g340r : Cedar.test (bits (idx 4)) (width (idx 4)) (slots (idx 4)) (2^254) (lower 3 4 false tile340 aux340).r = true := by decide +kernel
theorem g340i : Cedar.test (bits (idx 4)) (width (idx 4)) (slots (idx 4)) (2^254) (lower 3 4 false tile340 aux340).i = true := by decide +kernel

theorem fast340 : fast 3 4 false tile340 aux340 = true := by
  simp only [fast,tiny,Bool.and_eq_true]
  exact ⟨⟨⟨⟨n340r,n340i⟩,⟨m340r,m340i⟩⟩,⟨f340r,f340i⟩⟩,g340r,g340i⟩

end
end VortexM2.Ginkgo
