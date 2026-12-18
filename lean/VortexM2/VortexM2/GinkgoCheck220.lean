import VortexM2.GinkgoAux220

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

theorem n220r : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 2 2 tile220 aux220).r = true := by decide +kernel
theorem n220i : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 2 2 tile220 aux220).i = true := by decide +kernel
theorem m220r : Cedar.test (bits 8) (width 8) (slots 8) (2^121) (linkM 2 2 tile220 aux220).r = true := by decide +kernel
theorem m220i : Cedar.test (bits 8) (width 8) (slots 8) (2^121) (linkM 2 2 tile220 aux220).i = true := by decide +kernel
theorem f220r : Cedar.test (bits (idx 2)) (width (idx 2)) (slots (idx 2)) (2^(tol 2)) (middle 2 2 false aux220).r = true := by decide +kernel
theorem f220i : Cedar.test (bits (idx 2)) (width (idx 2)) (slots (idx 2)) (2^(tol 2)) (middle 2 2 false aux220).i = true := by decide +kernel
theorem g220r : Cedar.test (bits (idx 2)) (width (idx 2)) (slots (idx 2)) (2^254) (lower 2 2 false tile220 aux220).r = true := by decide +kernel
theorem g220i : Cedar.test (bits (idx 2)) (width (idx 2)) (slots (idx 2)) (2^254) (lower 2 2 false tile220 aux220).i = true := by decide +kernel

theorem fast220 : fast 2 2 false tile220 aux220 = true := by
  simp only [fast,tiny,Bool.and_eq_true]
  exact ⟨⟨⟨⟨n220r,n220i⟩,⟨m220r,m220i⟩⟩,⟨f220r,f220i⟩⟩,g220r,g220i⟩

end
end VortexM2.Ginkgo
