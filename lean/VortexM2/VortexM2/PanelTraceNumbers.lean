import VortexM2.PanelTraceExtension

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

variable {α : ℤ} {η ε : ℝ}

def Narrow (q : Grid 1 128) : Prop :=
  ∀ i < q.count, 5/4*(q.width i/2) < spanL (q.edge i+q.width i/2)

def Numbers (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (ε : ℝ) : Prop :=
  ∃ q : Grid 1 128, Narrow q ∧ ∀ i < q.count,
    spectrum 512 (probe m F α ∘ locate (q.edge i) (q.width i)) ≤ ε

theorem of_numbers (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (ha : |areaMean m F-target m α| ≤ slack)
    (he : ε + 32*noise + 8*2^438/2^512 ≤ η) (hc : Numbers m F α ε) :
    Checks m F α η := by
  obtain ⟨q,hw,hq⟩ := hc
  refine ⟨q,?_⟩
  intro i hi
  have hu : q.edge i+q.width i ≤ 128 := (q.last i).trans_le (q.right hi)
  refine ⟨512,⟨by decide,le_rfl⟩,_,ellipse ht hg hm ha (q.step i) (q.left i) hu (hw i hi),?_⟩
  exact (add_le_add (add_le_add (hq i hi) le_rfl) le_rfl).trans he

set_option exponentiation.threshold 1024 in
theorem numbers_two (h : Boxes.Second)
    (hc : Numbers 2 initialNewtonProfile Boxes.u2 (212/10^15)) :
    Primitive.Bands 2 initialNewtonProfile residualCap := by
  have he : Hol.source Density.a2 = Bridge.P2 := by rw [Hol.source,Density.original2]
  apply checks_two h
  exact of_numbers (M:=5*Real.pi) Atlas.test2 (by rw [he];exact Bridge.frame2)
    ⟨le_rfl,by decide⟩ (mean2 h) (by norm_num [noise]) hc

set_option exponentiation.threshold 1024 in
theorem numbers_three (h : Boxes.Third)
    (hc : Numbers 3 Solo.F Boxes.u3 (238/10^12)) :
    Primitive.Bands 3 Solo.F (24/100000000000) := by
  have he : Hol.source Density.a3 = Bridge.P3 := by rw [Hol.source,Density.original3]
  apply checks_three h
  exact of_numbers (M:=2*Real.pi) Atlas.test3 (by rw [he];exact Bridge.frame3)
    ⟨by decide,le_rfl⟩ (mean3 h) (by norm_num [noise]) hc

end
end VortexM2.PanelTrace
