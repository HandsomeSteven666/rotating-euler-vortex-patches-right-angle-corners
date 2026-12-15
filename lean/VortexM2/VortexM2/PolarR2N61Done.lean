import VortexM2.PolarVerified
import VortexM2.PolarR2N61B0
import VortexM2.PolarR2N61B4
import VortexM2.PolarR2N61B25
import VortexM2.PolarR2N61B46

open Set MeasureTheory Filter
namespace VortexM2.Polar
noncomputable section
open Fine (scale scale_pos)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open LogFit (oddSum)
variable {k n a' b' : ℕ}
variable {A X : ℤ}
open Bridge (R rp)
open Primitive (logAnti plane)
variable {q h w : ℝ} {P U Q H V : ℤ}
open LogFit (Block count input)
open PlaneFit (site)
variable {i : Fin 32} {j : ℕ} {c e : List ℕ} {b₀ : Block}

theorem doneR2N61 : Check FastQ.c2 FastQ.edges2 61 (10^14) := by
  refine verified (ds:=dataR2N61) ?_ (by decide +kernel)
  intro t
  by_cases h0 : t.val < 4
  · have he : matchesAt FastQ.c2 FastQ.edges2 61 dataR2N61 (0+(t.val-0)) :=
      checkR2N61B0 ⟨t.val-0,by omega⟩
    rwa [show 0+(t.val-0) = t.val by omega] at he
  by_cases h4 : t.val < 25
  · have he : matchesAt FastQ.c2 FastQ.edges2 61 dataR2N61 (4+(t.val-4)) :=
      checkR2N61B4 ⟨t.val-4,by omega⟩
    rwa [show 4+(t.val-4) = t.val by omega] at he
  by_cases h25 : t.val < 46
  · have he : matchesAt FastQ.c2 FastQ.edges2 61 dataR2N61 (25+(t.val-25)) :=
      checkR2N61B25 ⟨t.val-25,by omega⟩
    rwa [show 25+(t.val-25) = t.val by omega] at he
  have he : matchesAt FastQ.c2 FastQ.edges2 61 dataR2N61 (46+(t.val-46)) :=
      checkR2N61B46 ⟨t.val-46,by omega⟩
  rwa [show 46+(t.val-46) = t.val by omega] at he

end
end VortexM2.Polar
