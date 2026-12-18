import VortexM2.GinkgoAux350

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

theorem n350r : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 3 5 tile350 aux350).r = true := by decide +kernel
theorem n350i : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 3 5 tile350 aux350).i = true := by decide +kernel
theorem m350r : Cedar.test (bits 8) (width 8) (slots 8) (2^121) (linkM 3 5 tile350 aux350).r = true := by decide +kernel
theorem m350i : Cedar.test (bits 8) (width 8) (slots 8) (2^121) (linkM 3 5 tile350 aux350).i = true := by decide +kernel
theorem f350r : Cedar.test (bits (idx 5)) (width (idx 5)) (slots (idx 5)) (2^(tol 5)) (middle 3 5 false aux350).r = true := by decide +kernel
theorem f350i : Cedar.test (bits (idx 5)) (width (idx 5)) (slots (idx 5)) (2^(tol 5)) (middle 3 5 false aux350).i = true := by decide +kernel
theorem g350r : Cedar.test (bits (idx 5)) (width (idx 5)) (slots (idx 5)) (2^254) (lower 3 5 false tile350 aux350).r = true := by decide +kernel
theorem g350i : Cedar.test (bits (idx 5)) (width (idx 5)) (slots (idx 5)) (2^254) (lower 3 5 false tile350 aux350).i = true := by decide +kernel

theorem fast350 : fast 3 5 false tile350 aux350 = true := by
  simp only [fast,tiny,Bool.and_eq_true]
  exact ⟨⟨⟨⟨n350r,n350i⟩,⟨m350r,m350i⟩⟩,⟨f350r,f350i⟩⟩,g350r,g350i⟩

end
end VortexM2.Ginkgo
