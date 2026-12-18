import VortexM2.GinkgoAux321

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

theorem n321r : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 3 2 tile321 aux321).r = true := by decide +kernel
theorem n321i : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 3 2 tile321 aux321).i = true := by decide +kernel
theorem m321r : Cedar.test (bits 8) (width 8) (slots 8) (2^121) (linkM 3 2 tile321 aux321).r = true := by decide +kernel
theorem m321i : Cedar.test (bits 8) (width 8) (slots 8) (2^121) (linkM 3 2 tile321 aux321).i = true := by decide +kernel
theorem f321r : Cedar.test (bits (idx 2)) (width (idx 2)) (slots (idx 2)) (2^(tol 2)) (middle 3 2 true aux321).r = true := by decide +kernel
theorem f321i : Cedar.test (bits (idx 2)) (width (idx 2)) (slots (idx 2)) (2^(tol 2)) (middle 3 2 true aux321).i = true := by decide +kernel
theorem g321r : Cedar.test (bits (idx 2)) (width (idx 2)) (slots (idx 2)) (2^254) (lower 3 2 true tile321 aux321).r = true := by decide +kernel
theorem g321i : Cedar.test (bits (idx 2)) (width (idx 2)) (slots (idx 2)) (2^254) (lower 3 2 true tile321 aux321).i = true := by decide +kernel

theorem fast321 : fast 3 2 true tile321 aux321 = true := by
  simp only [fast,tiny,Bool.and_eq_true]
  exact ⟨⟨⟨⟨n321r,n321i⟩,⟨m321r,m321i⟩⟩,⟨f321r,f321i⟩⟩,g321r,g321i⟩

end
end VortexM2.Ginkgo
