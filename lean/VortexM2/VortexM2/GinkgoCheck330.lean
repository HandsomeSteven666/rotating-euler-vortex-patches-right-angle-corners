import VortexM2.GinkgoAux330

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

theorem n330r : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 3 3 tile330 aux330).r = true := by decide +kernel
theorem n330i : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 3 3 tile330 aux330).i = true := by decide +kernel
theorem m330r : Cedar.test (bits 8) (width 8) (slots 8) (2^121) (linkM 3 3 tile330 aux330).r = true := by decide +kernel
theorem m330i : Cedar.test (bits 8) (width 8) (slots 8) (2^121) (linkM 3 3 tile330 aux330).i = true := by decide +kernel
theorem f330r : Cedar.test (bits (idx 3)) (width (idx 3)) (slots (idx 3)) (2^(tol 3)) (middle 3 3 false aux330).r = true := by decide +kernel
theorem f330i : Cedar.test (bits (idx 3)) (width (idx 3)) (slots (idx 3)) (2^(tol 3)) (middle 3 3 false aux330).i = true := by decide +kernel
theorem g330r : Cedar.test (bits (idx 3)) (width (idx 3)) (slots (idx 3)) (2^254) (lower 3 3 false tile330 aux330).r = true := by decide +kernel
theorem g330i : Cedar.test (bits (idx 3)) (width (idx 3)) (slots (idx 3)) (2^254) (lower 3 3 false tile330 aux330).i = true := by decide +kernel

theorem fast330 : fast 3 3 false tile330 aux330 = true := by
  simp only [fast,tiny,Bool.and_eq_true]
  exact ⟨⟨⟨⟨n330r,n330i⟩,⟨m330r,m330i⟩⟩,⟨f330r,f330i⟩⟩,g330r,g330i⟩

end
end VortexM2.Ginkgo
