import VortexM2.FastQEdgeKernel

open Set MeasureTheory Filter
namespace VortexM2.FastQ
noncomputable section
open Wall (Poly val)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {p' : Poly} {i k n : ℕ} {A : Poly} {c : List ℕ}
open Fine (scale scale_pos)
variable {H : Poly} {j : ℕ} {α β : ℤ} {e : List ℕ}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem group3 (a : Fin 11) : ∀ b : Fin 16,
    passes c3 Density.h3 a3 b3 edges3 (16*a.val+b.val) = true := by
  fin_cases a <;> decide +kernel

theorem rows3 (j : Fin 176) : passes c3 Density.h3 a3 b3 edges3 j = true := by
  have h : passes c3 Density.h3 a3 b3 edges3 (16*(j.val/16)+j.val%16) = true :=
    group3 ⟨j.val/16, by omega⟩ ⟨j.val%16, by omega⟩
  rwa [Nat.div_add_mod] at h

end
end VortexM2.FastQ
