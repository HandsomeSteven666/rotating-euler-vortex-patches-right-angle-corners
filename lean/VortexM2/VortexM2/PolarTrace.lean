import VortexM2.PolarBound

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

theorem tests {d : ℕ} (hd : 0 < d) (hε : residualCap ≤ 24/(d:ℝ))
    (hr : ∀ j < 176, Range c e j) (ht : Tests c e d) :
    FastQ.Values c e (24/(d:ℝ)) := by
  intro j hj
  have hh := (abs_add_le _ _).trans
    (add_le_add (result_error (hr j hj)) (check_error hd (ht j hj)))
  rw [sub_add_cancel] at hh
  exact hh.trans (by linarith only [hε,show (1:ℝ)/2^73 ≤ residualCap by norm_num [residualCap]])

structure Trace (m : ℕ) (G : ℝ → ℝ) (L : Wall.Poly) (ε a b : ℝ)
    (c e : List ℕ) (d : ℕ) : Prop where
  bands : Primitive.Bands m G ε
  fixed : PlaneFit.Fixed m G L ε a b
  nodes : Tests c e d

theorem trace2 (h : Trace 2 initialNewtonProfile Density.h2 residualCap
    PlaneFit.a2 PlaneFit.b2 FastQ.c2 FastQ.edges2 (10^14)) :
    FastQ.Trace 2 initialNewtonProfile Density.h2 residualCap
      PlaneFit.a2 PlaneFit.b2 FastQ.c2 FastQ.edges2 := by
  have he : residualCap = (24:ℝ)/((10^14:ℕ):ℝ) := by norm_num [residualCap]
  refine ⟨h.bands,h.fixed,?_⟩
  rw [he]
  exact tests (by decide) he.le (fun _ hj => valid2 hj) h.nodes

theorem trace3 (h : Trace 3 Solo.F Density.h3 (24/100000000000)
    PlaneFit.a3 PlaneFit.b3 FastQ.c3 FastQ.edges3 (10^11)) :
    FastQ.Trace 3 Solo.F Density.h3 (24/100000000000)
      PlaneFit.a3 PlaneFit.b3 FastQ.c3 FastQ.edges3 := by
  have he : (24:ℝ)/100000000000 = (24:ℝ)/((10^11:ℕ):ℝ) := by norm_num
  refine ⟨h.bands,h.fixed,?_⟩
  rw [he]
  exact tests (by decide) (by norm_num [residualCap]) (fun _ hj => valid3 hj) h.nodes

end
end VortexM2.Polar
