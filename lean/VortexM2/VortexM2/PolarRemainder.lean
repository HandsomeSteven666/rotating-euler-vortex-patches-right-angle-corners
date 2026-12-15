import VortexM2.PolarTrace
import VortexM2.PolarR2N61Done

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

structure Rest2 : Prop where
  bands : Primitive.Bands 2 initialNewtonProfile residualCap
  fixed : PlaneFit.Fixed 2 initialNewtonProfile Density.h2 residualCap PlaneFit.a2 PlaneFit.b2
  nodes : ∀ j < 176, j ≠ 61 → Check FastQ.c2 FastQ.edges2 j (10^14)

theorem rest2 (h : Rest2) : Trace 2 initialNewtonProfile Density.h2 residualCap
    PlaneFit.a2 PlaneFit.b2 FastQ.c2 FastQ.edges2 (10^14) := by
  refine ⟨h.bands,h.fixed,fun j hj => ?_⟩
  by_cases he : j = 61
  · subst j
    exact doneR2N61
  · exact h.nodes _ hj he

theorem row61 : |FastQ.result FastQ.c2 FastQ.edges2 61| ≤ 68*residualCap := by
  have he := check_error (by decide) doneR2N61
  have hh := (abs_add_le _ _).trans
    (add_le_add (result_error (valid2 (j:=61) (by decide))) he)
  rw [sub_add_cancel] at hh
  exact hh.trans (by norm_num [residualCap])

end
end VortexM2.Polar
