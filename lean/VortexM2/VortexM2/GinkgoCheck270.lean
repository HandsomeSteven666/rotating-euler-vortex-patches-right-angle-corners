import VortexM2.GinkgoAux270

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

theorem n270r : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 2 7 tile270 aux270).r = true := by decide +kernel
theorem n270i : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 2 7 tile270 aux270).i = true := by decide +kernel
theorem m270r : Cedar.test (bits 8) (width 8) (slots 8) (2^121) (linkM 2 7 tile270 aux270).r = true := by decide +kernel
theorem m270i : Cedar.test (bits 8) (width 8) (slots 8) (2^121) (linkM 2 7 tile270 aux270).i = true := by decide +kernel
theorem f270r : Cedar.test (bits (idx 7)) (width (idx 7)) (slots (idx 7)) (2^(tol 7)) (middle 2 7 false aux270).r = true := by decide +kernel
theorem f270i : Cedar.test (bits (idx 7)) (width (idx 7)) (slots (idx 7)) (2^(tol 7)) (middle 2 7 false aux270).i = true := by decide +kernel
theorem g270r : Cedar.test (bits (idx 7)) (width (idx 7)) (slots (idx 7)) (2^254) (lower 2 7 false tile270 aux270).r = true := by decide +kernel
theorem g270i : Cedar.test (bits (idx 7)) (width (idx 7)) (slots (idx 7)) (2^254) (lower 2 7 false tile270 aux270).i = true := by decide +kernel

theorem fast270 : fast 2 7 false tile270 aux270 = true := by
  simp only [fast,tiny,Bool.and_eq_true]
  exact ⟨⟨⟨⟨n270r,n270i⟩,⟨m270r,m270i⟩⟩,⟨f270r,f270i⟩⟩,g270r,g270i⟩

end
end VortexM2.Ginkgo
