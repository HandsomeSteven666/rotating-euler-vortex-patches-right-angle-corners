import VortexM2.StraightR3N16B0
import VortexM2.StraightR3N16B4
import VortexM2.StraightR3N16B25
import VortexM2.StraightR3N16B46

open Set MeasureTheory Filter
namespace VortexM2.Straight
noncomputable section
open LogFit (Block)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {k n j : ℕ} {i : Fin 32} {b₀ : Block}

theorem doneR3N16 : Polar.Check FastQ.c3 FastQ.edges3 16 (10^11) := by
  refine Polar.verified (ds:=Polar.dataR3N16) ?_ (by decide +kernel)
  intro t
  apply sound poly3_eq
  by_cases h0 : t.val < 4
  · have he : passes poly3 FastQ.edges3 16 Polar.dataR3N16 (0+(t.val-0)) :=
      checkR3N16B0 ⟨t.val-0,by omega⟩
    rwa [show 0+(t.val-0) = t.val by omega] at he
  by_cases h4 : t.val < 25
  · have he : passes poly3 FastQ.edges3 16 Polar.dataR3N16 (4+(t.val-4)) :=
      checkR3N16B4 ⟨t.val-4,by omega⟩
    rwa [show 4+(t.val-4) = t.val by omega] at he
  by_cases h25 : t.val < 46
  · have he : passes poly3 FastQ.edges3 16 Polar.dataR3N16 (25+(t.val-25)) :=
      checkR3N16B25 ⟨t.val-25,by omega⟩
    rwa [show 25+(t.val-25) = t.val by omega] at he
  have he : passes poly3 FastQ.edges3 16 Polar.dataR3N16 (46+(t.val-46)) :=
      checkR3N16B46 ⟨t.val-46,by omega⟩
  rwa [show 46+(t.val-46) = t.val by omega] at he

end
end VortexM2.Straight
