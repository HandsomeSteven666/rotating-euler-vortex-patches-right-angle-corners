import VortexM2.GinkgoAux371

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

theorem n371r : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 3 7 tile371 aux371).r = true := by decide +kernel
theorem n371i : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 3 7 tile371 aux371).i = true := by decide +kernel
theorem m371r : Cedar.test (bits 8) (width 8) (slots 8) (2^121) (linkM 3 7 tile371 aux371).r = true := by decide +kernel
theorem m371i : Cedar.test (bits 8) (width 8) (slots 8) (2^121) (linkM 3 7 tile371 aux371).i = true := by decide +kernel
theorem f371r : Cedar.test (bits (idx 7)) (width (idx 7)) (slots (idx 7)) (2^(tol 7)) (middle 3 7 true aux371).r = true := by decide +kernel
theorem f371i : Cedar.test (bits (idx 7)) (width (idx 7)) (slots (idx 7)) (2^(tol 7)) (middle 3 7 true aux371).i = true := by decide +kernel
theorem g371r : Cedar.test (bits (idx 7)) (width (idx 7)) (slots (idx 7)) (2^254) (lower 3 7 true tile371 aux371).r = true := by decide +kernel
theorem g371i : Cedar.test (bits (idx 7)) (width (idx 7)) (slots (idx 7)) (2^254) (lower 3 7 true tile371 aux371).i = true := by decide +kernel

theorem fast371 : fast 3 7 true tile371 aux371 = true := by
  simp only [fast,tiny,Bool.and_eq_true]
  exact ⟨⟨⟨⟨n371r,n371i⟩,⟨m371r,m371i⟩⟩,⟨f371r,f371i⟩⟩,g371r,g371i⟩

end
end VortexM2.Ginkgo
