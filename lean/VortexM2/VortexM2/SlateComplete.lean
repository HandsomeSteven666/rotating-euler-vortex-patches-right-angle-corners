import VortexM2.SlateSound
import VortexM2.SlateRowsA
import VortexM2.SlateRowsB
import VortexM2.SlateRowsC
import VortexM2.SlateRowsD
import VortexM2.SlateRowsE
import VortexM2.SlateRowsF
import VortexM2.SlateRowsG
import VortexM2.SlateRowsH
import VortexM2.SlateRowsI
import VortexM2.SlateRowsJ

open Set MeasureTheory Filter
namespace VortexM2.Slate
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth Mesh
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

theorem block_pass (h : Block m n) (ha : m ≤ i) (hb : i < n) (hl : i ≤ j) (hu : j ≤ 48) :
    Pass i j := by
  have hx := h ⟨i-m,by omega⟩ ⟨j-i,by dsimp only;omega⟩
  dsimp only at hx
  rw [Nat.add_sub_of_le ha,Nat.add_sub_of_le hl] at hx
  exact sound hl hu hx

theorem verified : All := by
  intro i hi j hl hu
  by_cases hA : i < 3
  · exact block_pass rowsA (by omega) hA hl hu
  by_cases hB : i < 6
  · exact block_pass rowsB (by omega) hB hl hu
  by_cases hC : i < 9
  · exact block_pass rowsC (by omega) hC hl hu
  by_cases hD : i < 13
  · exact block_pass rowsD (by omega) hD hl hu
  by_cases hE : i < 17
  · exact block_pass rowsE (by omega) hE hl hu
  by_cases hF : i < 21
  · exact block_pass rowsF (by omega) hF hl hu
  by_cases hG : i < 26
  · exact block_pass rowsG (by omega) hG hl hu
  by_cases hH : i < 32
  · exact block_pass rowsH (by omega) hH hl hu
  by_cases hI : i < 40
  · exact block_pass rowsI (by omega) hI hl hu
  exact block_pass rowsJ (by omega) (by omega) hl hu

theorem grid : Mesh.Tests := tests verified

theorem result : ∃ G Ω, CertifiedMfoldRightAnglePatch 4 G Ω ∧ 1/4 < Ω := four verified

#print axioms verified
#print axioms result

end
end VortexM2.Slate
