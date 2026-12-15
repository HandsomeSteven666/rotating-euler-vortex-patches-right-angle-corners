import VortexM2.Stage10
import VortexM2.LayerComplete

namespace VortexM2

def LayerCells : Prop :=
  ∀ m : ℕ, 5 ≤ m → m ≤ 8 → Layer.Pending m

theorem layer_cells_of_exterior (h : ExteriorCells) : LayerCells :=
  fun m hm hu => Layer.previous (h m hm hu)

theorem strict_ge_five_of_layers (cells : LayerCells) (m : ℕ) (hm : 5 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ 1/4 < Ω := by
  rcases le_or_gt m 8 with h|h
  · exact Layer.existence hm h (cells m hm h)
  exact Wedge.strict_ge_nine m h

theorem strict_all_of_layers (e2 : Corner.Two) (nodes : Nodes.Inputs)
    (e3 : Scalar.Three) (e4 : Scalar.Four) (cells : LayerCells) :
    ∀ m : ℕ, 2 ≤ m → ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧
      (5 ≤ m → 1/4 < Ω) := by
  intro m hm
  rcases le_or_gt 5 m with hi|hi
  · obtain ⟨G,Ω,hg,hs⟩ := strict_ge_five_of_layers cells m hi
    exact ⟨G,Ω,hg,fun _ => hs⟩
  have h : ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω := by
    by_cases h2 : m = 2
    · subst m
      exact Scalar.two e2.full nodes
    exact Low.strict34 e3.full.full.full e4.full.full.full m (by omega)
  obtain ⟨G,Ω,hg⟩ := h
  exact ⟨G,Ω,hg,fun h5 => (hi.not_le h5).elim⟩

#check strict_all_of_layers
#check Layer.improves
#check Layer.bottom
#check Layer.signs
#check ContactArc.strict_margin
#check ContactArc.outstanding
#print Corner.Two
#print Nodes.Inputs
#print Scalar.Three
#print Scalar.Four
#print LayerCells
#print Layer.TwoScores
#print Layer.Pending
#print axioms ContactArc.outstanding
#print axioms ContactArc.strict_margin
#print axioms Layer.bottom
#print axioms Layer.improves
#print axioms Layer.signs
#print axioms Layer.existence
#print axioms Wedge.strict_ge_nine
#print axioms strict_ge_five_of_layers
#print axioms strict_all_of_layers

end VortexM2
