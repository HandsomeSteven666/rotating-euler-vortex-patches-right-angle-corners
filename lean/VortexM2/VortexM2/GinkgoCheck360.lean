import VortexM2.GinkgoAux360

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

theorem n360r : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 3 6 tile360 aux360).r = true := by decide +kernel
theorem n360i : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 3 6 tile360 aux360).i = true := by decide +kernel
theorem m360r : Cedar.test (bits 8) (width 8) (slots 8) (2^121) (linkM 3 6 tile360 aux360).r = true := by decide +kernel
theorem m360i : Cedar.test (bits 8) (width 8) (slots 8) (2^121) (linkM 3 6 tile360 aux360).i = true := by decide +kernel
theorem f360r : Cedar.test (bits (idx 6)) (width (idx 6)) (slots (idx 6)) (2^(tol 6)) (middle 3 6 false aux360).r = true := by decide +kernel
theorem f360i : Cedar.test (bits (idx 6)) (width (idx 6)) (slots (idx 6)) (2^(tol 6)) (middle 3 6 false aux360).i = true := by decide +kernel
theorem g360r : Cedar.test (bits (idx 6)) (width (idx 6)) (slots (idx 6)) (2^254) (lower 3 6 false tile360 aux360).r = true := by decide +kernel
theorem g360i : Cedar.test (bits (idx 6)) (width (idx 6)) (slots (idx 6)) (2^254) (lower 3 6 false tile360 aux360).i = true := by decide +kernel

theorem fast360 : fast 3 6 false tile360 aux360 = true := by
  simp only [fast,tiny,Bool.and_eq_true]
  exact ⟨⟨⟨⟨n360r,n360i⟩,⟨m360r,m360i⟩⟩,⟨f360r,f360i⟩⟩,g360r,g360i⟩

end
end VortexM2.Ginkgo
