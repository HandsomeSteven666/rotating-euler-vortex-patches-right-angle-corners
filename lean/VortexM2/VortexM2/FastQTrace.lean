import VortexM2.FastQValues
import VortexM2.FastQRows2
import VortexM2.FastQRows3

open Set MeasureTheory Filter
namespace VortexM2.FastQ
noncomputable section
open Wall (Poly val)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {p' : Poly} {i k n : ℕ} {A : Poly} {c : List ℕ}
open Fine (scale scale_pos)
variable {H : Poly} {j : ℕ} {α β : ℤ} {e : List ℕ}

open Bridge (P2 P3)

structure Trace (m : ℕ) (G : ℝ → ℝ) (H : Poly) (ε a b : ℝ) (c e : List ℕ) : Prop where
  bands : Primitive.Bands m G ε
  fixed : PlaneFit.Fixed m G H ε a b
  nodes : Values c e ε

theorem trace2 (h : Trace 2 initialNewtonProfile Density.h2 residualCap
    PlaneFit.a2 PlaneFit.b2 c2 edges2) :
    Moments.Trace 2 P2 initialNewtonProfile Density.h2 residualCap := by
  have hv := values (ε:=residualCap) le_rfl (H:=Density.h2) (by decide) rows2 h.nodes
  rw [show reduced a2 = PlaneFit.a2 by norm_num [reduced,a2,ten,PlaneFit.a2],
      show reduced b2 = PlaneFit.b2 by norm_num [reduced,b2,ten,PlaneFit.b2]] at hv
  exact ⟨h.bands,PlaneFit.to_nodes Bridge.frame2 Flat.lip2 two Hol.short2
    (by rw [abs_le]; norm_num [PlaneFit.b2]) le_rfl h.fixed hv⟩

theorem trace3 (h : Trace 3 Solo.F Density.h3 (24/100000000000)
    PlaneFit.a3 PlaneFit.b3 c3 edges3) :
    Moments.Trace 3 P3 Solo.F Density.h3 (24/100000000000) := by
  have hε : residualCap ≤ 24/100000000000 := by norm_num [residualCap]
  have hv := values hε (H:=Density.h3) (by decide) rows3 h.nodes
  rw [show reduced a3 = PlaneFit.a3 by norm_num [reduced,a3,ten,PlaneFit.a3],
      show reduced b3 = PlaneFit.b3 by norm_num [reduced,b3,ten,PlaneFit.b3]] at hv
  exact ⟨h.bands,PlaneFit.to_nodes Bridge.frame3 Flat.lip3 three Hol.short3
    (by rw [abs_le]; norm_num [PlaneFit.b3]) hε h.fixed hv⟩

end
end VortexM2.FastQ
