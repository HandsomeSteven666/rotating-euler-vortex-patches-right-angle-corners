import VortexM2.CrestGroupA
import VortexM2.CrestGroupB
import VortexM2.CrestGroupC
import VortexM2.CrestGroupD
import VortexM2.CrestGroupE
import VortexM2.CrestGroupF
import VortexM2.CrestGroupG
import VortexM2.CrestGroupH
import VortexM2.CrestGroupI

open Set MeasureTheory
namespace VortexM2.Crest
open Ridge BInt
noncomputable section
variable {d s y t x z a b : ℝ} {F : ℝ → ℝ} {m i j : ℕ}
local notation "P" => (prec:ℝ)

theorem ok_group {n : ℕ} (h : Group n 14) (hl : n ≤ i) (hu : i < n + 14) :
    test i = true := by
  have hh := h ⟨i-n,by omega⟩
  dsimp only at hh
  rwa [Nat.add_sub_of_le hl] at hh

theorem verified (hi : i ∈ Icc 3 128) : test i = true := by
  obtain ⟨hl,hu⟩ := hi
  by_cases h0 : i < 17
  · exact ok_group groupA (by omega) h0
  by_cases h1 : i < 31
  · exact ok_group groupB (by omega) h1
  by_cases h2 : i < 45
  · exact ok_group groupC (by omega) h2
  by_cases h3 : i < 59
  · exact ok_group groupD (by omega) h3
  by_cases h4 : i < 73
  · exact ok_group groupE (by omega) h4
  by_cases h5 : i < 87
  · exact ok_group groupF (by omega) h5
  by_cases h6 : i < 101
  · exact ok_group groupG (by omega) h6
  by_cases h7 : i < 115
  · exact ok_group groupH (by omega) h7
  exact ok_group groupI (by omega) (by omega)

def Positive (m : ℕ) := ∀ j : Fin 125, 0 < bottom (box m (3+j.val))
instance (m : ℕ) : Decidable (Positive m) := by unfold Positive; infer_instance
theorem pos2 : Positive 2 := by decide +kernel
theorem pos3 : Positive 3 := by decide +kernel

theorem bottom_pos (h : Positive m) (hi : i ∈ Ico 3 128) : 0 < bottom (box m i) := by
  obtain ⟨hl,hu⟩ := hi
  have hh := h ⟨i-3,by omega⟩
  dsimp only at hh
  rwa [Nat.add_sub_of_le hl] at hh

end
end VortexM2.Crest
