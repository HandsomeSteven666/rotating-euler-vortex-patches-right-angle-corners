import VortexM2.NodeData
import VortexM2.RatElementaryEval
import Mathlib.Data.Real.Pi.Bounds

namespace VortexM2.Nodes
open RatInterval
noncomputable section

def angle (n : ℕ) := Real.pi / (2*n)
def start (n : ℕ) : RatInterval :=
  ⟨(314159265358979323846/10^20)/(2*n), (314159265358979323847/10^20)/(2*n)⟩

def Seed (n : ℕ) (a : ℤ) :=
  let I := start n
  let J := cosGrid 64 10 I
  |I.midpoint|/(11:ℚ) ≤ 1/2 ∧ (a:ℚ)-10 ≤ 10^16*J.lo ∧ 10^16*J.hi ≤ (a:ℚ)+10

theorem seed (n : ℕ) (a : ℤ) (e : Seed n a) :
    |(10:ℝ)^16*Real.cos (angle n) - a| ≤ 10 := by
  have hp : (start n).Encloses (angle n) := by
    simp only [RatInterval.Encloses,start,angle]
    push_cast
    constructor
    · apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [Real.pi_gt_d20]
    · apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [Real.pi_lt_d20]
  obtain ⟨h1,h2,h3⟩ := e
  have hq : |(start n).midpoint|/((10:ℕ).succ:ℚ) ≤ 1/2 := by simpa using h1
  obtain ⟨hl,hu⟩ := cosGrid_sound 64 10 hp hq
  have h2' := (Rat.cast_le (K := ℝ)).mpr h2
  have h3' := (Rat.cast_le (K := ℝ)).mpr h3
  push_cast at h2' h3'
  rw [abs_le]
  constructor
  · linarith
  · linarith

def Supported (n : ℕ) := n = 56 ∨ n = 72 ∨ n = 128

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem seed56 : Seed 56 9996066263830529 := by unfold Seed; decide +kernel
theorem seed72 : Seed 72 9997620270799091 := by unfold Seed; decide +kernel
theorem seed128 : Seed 128 9999247018391445 := by unfold Seed; decide +kernel

theorem base {n : ℕ} (h : Supported n) :
    let p := table tables n
    cosine p 0 = 10000000000000000 ∧ |(10:ℝ)^16*Real.cos (angle n)-cosine p 1| ≤ 10 ∧
    allAngles p (4*n) = true := by
  rcases h with rfl|rfl|rfl
  · change cosine t56 0 = _ ∧ |(10:ℝ)^16*Real.cos (angle 56)-cosine t56 1| ≤ _ ∧ _
    rw [table56.2.1]
    exact ⟨table56.1,seed _ _ seed56,table56.2.2⟩
  · change cosine t72 0 = _ ∧ |(10:ℝ)^16*Real.cos (angle 72)-cosine t72 1| ≤ _ ∧ _
    rw [table72.2.1]
    exact ⟨table72.1,seed _ _ seed72,table72.2.2⟩
  · change cosine t128 0 = _ ∧ |(10:ℝ)^16*Real.cos (angle 128)-cosine t128 1| ≤ _ ∧ _
    rw [table128.2.1]
    exact ⟨table128.1,seed _ _ seed128,table128.2.2⟩

#print axioms base
end
end VortexM2.Nodes
