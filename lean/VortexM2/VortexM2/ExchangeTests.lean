import VortexM2.ExchangeAdjacent
import VortexM2.ExchangeSlab

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

def lower : ℝ := (2:ℝ)^(-32:ℤ)

def Panels2 : Prop :=
  ∃ I : Dozen.Id → Bracket, (∀ i, Stored 2 Scalar.old (Dozen.ratio i) (I i)) ∧
    Partition (fun a b => ∃ j, (∀ d ∈ Ioc a b, slot j d) ∧
      Slab 2 Scalar.old (pair I j) (107/125) a b) lower Real.pi

def Panels3 : Prop :=
  ∃ I : Bracket, Stored 3 Solo.F Solo.ratio I ∧
    Partition (Slab 3 Solo.F (single I) (17/20)) lower Real.pi

theorem two (h : Panels2) : Two := by
  obtain ⟨I,hI,hp⟩ := h
  refine ⟨I,fun i => (hI i).verified,?_⟩
  intro d hd
  obtain ⟨a,b,he,j,hs,hq⟩ := hp.locate hd
  rw [blend_pair I (hs _ he)]
  exact hq.row he (Span.outer_phase hd)

theorem three (h : Panels3) : Three := by
  obtain ⟨I,hI,hp⟩ := h
  refine ⟨I,hI.verified,?_⟩
  intro d hd
  obtain ⟨a,b,he,hq⟩ := hp.locate hd
  exact hq.row he (Span.outer_phase hd)

end
end VortexM2.Exchange
