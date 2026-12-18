import VortexM2.GinkgoAux271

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

theorem n271r : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 2 7 tile271 aux271).r = true := by decide +kernel
theorem n271i : Cedar.test (bits 8) (width 8) (slots 8) (2^117) (linkN 2 7 tile271 aux271).i = true := by decide +kernel
theorem m271r : Cedar.test (bits 8) (width 8) (slots 8) (2^121) (linkM 2 7 tile271 aux271).r = true := by decide +kernel
theorem m271i : Cedar.test (bits 8) (width 8) (slots 8) (2^121) (linkM 2 7 tile271 aux271).i = true := by decide +kernel
theorem f271r : Cedar.test (bits (idx 7)) (width (idx 7)) (slots (idx 7)) (2^(tol 7)) (middle 2 7 true aux271).r = true := by decide +kernel
theorem f271i : Cedar.test (bits (idx 7)) (width (idx 7)) (slots (idx 7)) (2^(tol 7)) (middle 2 7 true aux271).i = true := by decide +kernel
theorem g271r : Cedar.test (bits (idx 7)) (width (idx 7)) (slots (idx 7)) (2^254) (lower 2 7 true tile271 aux271).r = true := by decide +kernel
theorem g271i : Cedar.test (bits (idx 7)) (width (idx 7)) (slots (idx 7)) (2^254) (lower 2 7 true tile271 aux271).i = true := by decide +kernel

theorem fast271 : fast 2 7 true tile271 aux271 = true := by
  simp only [fast,tiny,Bool.and_eq_true]
  exact ⟨⟨⟨⟨n271r,n271i⟩,⟨m271r,m271i⟩⟩,⟨f271r,f271i⟩⟩,g271r,g271i⟩

end
end VortexM2.Ginkgo
