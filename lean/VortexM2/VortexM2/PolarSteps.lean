import VortexM2.PolarTable

open Set MeasureTheory Filter
namespace VortexM2.Polar
noncomputable section
open Fine (scale scale_pos)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open LogFit (oddSum)
variable {k n a' b' : ℕ}

def step (k : ℕ) : Prop :=
  logBase (k+1) = logBase k + logStep 1 (513+2*k) ∧
  angBase (k+1) = angBase k + angle 256 (65536+k*(k+1))

instance (k : ℕ) : Decidable (step k) := by unfold step; infer_instance

theorem origin : logBase 0 = 0 ∧ angBase 0 = 0 := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem check (a : Fin 16) : ∀ b : Fin 16, step (16*a.val+b.val) := by
  fin_cases a <;> decide +kernel

theorem steps (hk : k < 256) : step k := by
  have h : step (16*(k/16)+k%16) := check ⟨k/16,by omega⟩ ⟨k%16,by omega⟩
  rwa [Nat.div_add_mod] at h

end
end VortexM2.Polar
