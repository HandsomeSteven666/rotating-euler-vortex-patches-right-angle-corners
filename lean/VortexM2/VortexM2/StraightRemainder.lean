import VortexM2.StraightR3N16Done

open Set MeasureTheory Filter
namespace VortexM2.Straight
noncomputable section
open LogFit (Block)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {k n j : ℕ} {i : Fin 32} {b₀ : Block}

structure Rest3 : Prop where
  bands : Primitive.Bands 3 Solo.F (24/100000000000)
  fixed : PlaneFit.Fixed 3 Solo.F Density.h3 (24/100000000000) PlaneFit.a3 PlaneFit.b3
  nodes : ∀ j < 176, j ≠ 16 → Polar.Check FastQ.c3 FastQ.edges3 j (10^11)

theorem rest3 (h : Rest3) : Polar.Trace 3 Solo.F Density.h3 (24/100000000000)
    PlaneFit.a3 PlaneFit.b3 FastQ.c3 FastQ.edges3 (10^11) := by
  refine ⟨h.bands,h.fixed,fun j hj => ?_⟩
  by_cases he : j = 16
  · subst j
    exact doneR3N16
  · exact h.nodes _ hj he

theorem row16 : |FastQ.result FastQ.c3 FastQ.edges3 16| ≤ 68*(24/100000000000) := by
  have he := Polar.check_error (by decide) doneR3N16
  have hh := (abs_add_le _ _).trans
    (add_le_add (Polar.result_error (Polar.valid3 (j:=16) (by decide))) he)
  rw [sub_add_cancel] at hh
  exact hh.trans (by norm_num)

end
end VortexM2.Straight
