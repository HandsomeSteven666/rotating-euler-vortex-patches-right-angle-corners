import VortexM2.GinkgoAux210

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

theorem n210r : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 2 1 tile210 aux210).r = true := by decide +kernel
theorem n210i : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 2 1 tile210 aux210).i = true := by decide +kernel
theorem m210r : Cedar.test (bits 8) (width 8) (slots 8) (2^121) (linkM 2 1 tile210 aux210).r = true := by decide +kernel
theorem m210i : Cedar.test (bits 8) (width 8) (slots 8) (2^121) (linkM 2 1 tile210 aux210).i = true := by decide +kernel
theorem f210r : Cedar.test (bits (idx 1)) (width (idx 1)) (slots (idx 1)) (2^(tol 1)) (middle 2 1 false aux210).r = true := by decide +kernel
theorem f210i : Cedar.test (bits (idx 1)) (width (idx 1)) (slots (idx 1)) (2^(tol 1)) (middle 2 1 false aux210).i = true := by decide +kernel
theorem g210r : Cedar.test (bits (idx 1)) (width (idx 1)) (slots (idx 1)) (2^254) (lower 2 1 false tile210 aux210).r = true := by decide +kernel
theorem g210i : Cedar.test (bits (idx 1)) (width (idx 1)) (slots (idx 1)) (2^254) (lower 2 1 false tile210 aux210).i = true := by decide +kernel

theorem fast210 : fast 2 1 false tile210 aux210 = true := by
  simp only [fast,tiny,Bool.and_eq_true]
  exact ⟨⟨⟨⟨n210r,n210i⟩,⟨m210r,m210i⟩⟩,⟨f210r,f210i⟩⟩,g210r,g210i⟩

end
end VortexM2.Ginkgo
