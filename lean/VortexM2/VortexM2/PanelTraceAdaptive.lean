import VortexM2.PanelTraceWideEllipse

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

open BoundaryLog
variable {α : ℤ}


variable {ε η : ℝ}

/-- The level changes the node count and the complex majorant together. -/
def Feasible (a h : ℝ) (k : ℕ) : Prop :=
  k ≤ 6 ∧ a+h ≤ 9+20*(k:ℝ) ∧ 5/4*(h/2) < strideL (a+h/2)

def Adaptive (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (ε : ℝ) : Prop :=
  ∃ q : Grid 1 128, ∀ i < q.count, ∃ k, Feasible (q.edge i) (q.width i) k ∧
    spectrum (samples k) (probe m F α ∘ locate (q.edge i) (q.width i)) ≤ ε

theorem adaptive (ht : Atlas.test A = true) (hb : bends A = true)
    (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (ha : |areaMean m F-target m α| ≤ slack)
    (he : ε + 32*noise + 1/2^55 ≤ η) (hc : Adaptive m F α ε) :
    Checks m F α η := by
  obtain ⟨q,hq⟩ := hc
  refine ⟨q,?_⟩
  intro i hi
  obtain ⟨k,⟨hk,hu,hw⟩,hh⟩ := hq i hi
  refine ⟨samples k,⟨by unfold samples;omega,by unfold samples;omega⟩,_,
    wide_ellipse ht hb hg hm ha (q.step i) (q.left i) hu hw,?_⟩
  rw [tier_error]
  exact (add_le_add (add_le_add hh le_rfl) le_rfl).trans he

theorem adaptive_two (h : Boxes.Second)
    (hc : Adaptive 2 initialNewtonProfile Boxes.u2 (212/10^15)) :
    Primitive.Bands 2 initialNewtonProfile residualCap := by
  have he : Hol.source Density.a2 = Bridge.P2 := by rw [Hol.source,Density.original2]
  apply checks_two h
  exact adaptive (M:=5*Real.pi) Atlas.test2 bends_two (by rw [he];exact Bridge.frame2)
    ⟨le_rfl,by decide⟩ (mean2 h) (by norm_num [noise]) hc

theorem adaptive_three (h : Boxes.Third)
    (hc : Adaptive 3 Solo.F Boxes.u3 (238/10^12)) :
    Primitive.Bands 3 Solo.F (24/100000000000) := by
  have he : Hol.source Density.a3 = Bridge.P3 := by rw [Hol.source,Density.original3]
  apply checks_three h
  exact adaptive (M:=2*Real.pi) Atlas.test3 bends_three (by rw [he];exact Bridge.frame3)
    ⟨by decide,le_rfl⟩ (mean3 h) (by norm_num [noise]) hc

end
end VortexM2.PanelTrace
