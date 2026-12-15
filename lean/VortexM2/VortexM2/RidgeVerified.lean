import VortexM2.NewtonBall
import VortexM2.RidgeRowsA
import VortexM2.RidgeRowsB
import VortexM2.RidgeRowsC
import VortexM2.RidgeRowsD
import VortexM2.RidgeRowsE
import VortexM2.RidgeRowsF
import VortexM2.RidgeRowsG
import VortexM2.RidgeRowsH
import VortexM2.RidgeRowsI
import VortexM2.RidgeRowsJ

open Set
namespace VortexM2.Ridge
noncomputable section
variable {d s y t x z a b : ℝ} {F : ℝ → ℝ} {m i j : ℕ}

theorem block_pass {n : ℕ} (h : Block m n 22) (ha : n ≤ i) (hb : i < n+22) :
    pass m i = true := by
  have hh := h ⟨i-n,by omega⟩
  dsimp only at hh
  rwa [Nat.add_sub_of_le ha] at hh

theorem pass2 (hi : i ∈ Ico 18 128) : pass 2 i = true := by
  obtain ⟨hl,hu⟩ := hi
  by_cases h0 : i < 40
  · exact block_pass rowsA (by omega) h0
  by_cases h1 : i < 62
  · exact block_pass rowsB (by omega) h1
  by_cases h2 : i < 84
  · exact block_pass rowsC (by omega) h2
  by_cases h3 : i < 106
  · exact block_pass rowsD (by omega) h3
  exact block_pass rowsE (by omega) (by omega)

theorem pass3 (hi : i ∈ Ico 18 128) : pass 3 i = true := by
  obtain ⟨hl,hu⟩ := hi
  by_cases h0 : i < 40
  · exact block_pass rowsF (by omega) h0
  by_cases h1 : i < 62
  · exact block_pass rowsG (by omega) h1
  by_cases h2 : i < 84
  · exact block_pass rowsH (by omega) h2
  by_cases h3 : i < 106
  · exact block_pass rowsI (by omega) h3
  exact block_pass rowsJ (by omega) (by omega)

#print axioms pass2
#print axioms pass3

end
end VortexM2.Ridge
