import VortexM2.RimMajorant

open Set MeasureTheory Filter
namespace VortexM2.Rim
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth
open Five (logs)

def Dominated (a b : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, Integrable f (heightMeasure roof) ∧ (∫ y, f y ∂heightMeasure roof) ≤ 0 ∧
    ∀ᵐ y ∂heightMeasure roof, ∀ r ∈ rangeAt a b y, weight 4 y * Fourth.balance a b y r ≤ f y

theorem edge (ha : Edge a) (hb : Edge b) : Dominated a b := by
  obtain ⟨hi,he⟩ := bound_int hb.2
  refine ⟨_,hi,he,?_⟩
  filter_upwards [regular] with y hy
  exact fun _ hr => covers ha hb hy hr

def Interior : Prop := ∀ a ∈ Ioc 0 (Real.pi - 1/10), ∀ b ∈ Icc a Real.pi, Dominated a b

theorem strips (h : Interior) : Fourth.Strips := by
  intro a ha b hb
  rcases le_total a (Real.pi-1/10) with h'|h'
  · exact h _ ⟨ha.1,h'⟩ _ hb
  exact edge ⟨h',ha.2⟩ ⟨h'.trans hb.1,hb.2⟩

theorem four_of_interior (h : Interior) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch 4 G Ω ∧ 1/4 < Ω :=
  Fourth.four_of_strips (strips h)

#print axioms edge
#print axioms four_of_interior

end
end VortexM2.Rim
