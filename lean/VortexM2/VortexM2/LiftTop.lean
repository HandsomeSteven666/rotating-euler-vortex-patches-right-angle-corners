import VortexM2.LiftWall

open Set MeasureTheory Filter
namespace VortexM2.Lift
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}


open Arch

variable {ts : List ℝ}

/-- The far-half estimate restores the sign at the last angle without
    a speed restriction or an upper bound on the test heights. -/
theorem top_pos (hm : 1 ≤ m) (hM : M ∈ Icc 1 6) (hbM : 2/(m:ℝ)*M ≤ 6/5)
    (hg : G ∈ strip lo (hi M)) (hf : raiseAt m M lo (hi M) ts G = G) :
    0 ≤ H m G Real.pi (G Real.pi) := by
  have e := Arch.cone hM
  have hd : Real.pi ∈ Ioc 0 Real.pi := ⟨Real.pi_pos,le_rfl⟩
  have hl := (sides hm hM hbM hg hd).1
  exact recover hm e hg hf (fun h => (lt_irrefl _ h).elim) hd hl

end
end VortexM2.Lift
