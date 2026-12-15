import VortexM2.Stage15
import VortexM2.SharpComplete

namespace VortexM2

def SharpCells : Prop := ∀ m : ℕ, 5 ≤ m → m ≤ 8 → Sharp.Pending m

theorem sharp_cells_of_angles (h : AngleCells) : SharpCells :=
  fun m hm hu => Sharp.previous (h m hm hu)

theorem strict_ge_five_of_sharp (cells : SharpCells) (m : ℕ) (hm : 5 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ 1/4 < Ω := by
  rcases le_or_gt m 8 with h|h
  · exact Sharp.existence hm h (cells m hm h)
  exact Wedge.strict_ge_nine m h

theorem strict_all_of_sharp (e2 : Ceiling.Two) (nodes : Nodes.Inputs)
    (e3 : Angle.Three) (e4 : Angle.Four) (cells : SharpCells) :
    ∀ m : ℕ, 2 ≤ m → ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧
      (5 ≤ m → 1/4 < Ω) := by
  intro m hm
  rcases le_or_gt 5 m with hi|hi
  · obtain ⟨G,Ω,hg,hs⟩ := strict_ge_five_of_sharp cells m hi
    exact ⟨G,Ω,hg,fun _ => hs⟩
  have h : ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω := by
    by_cases h2 : m = 2
    · subst m
      exact Scalar.two e2.full.full nodes
    exact Low.strict34 e3.full.full.full.full.full e4.full.full.full.full.full m (by omega)
  obtain ⟨G,Ω,hg⟩ := h
  exact ⟨G,Ω,hg,fun h5 => (hi.not_le h5).elim⟩

#check strict_all_of_sharp
#check Sharp.cost
#check Sharp.flux_low
#check Sharp.signs
#check Sharp.removed
#check Sharp.outstanding
#print Ceiling.Two
#print Ceiling.Exterior
#print Nodes.Inputs
#print Angle.Three
#print Angle.Four
#print Angle.Trace
#print SharpCells
#print Sharp.Pending
#print Sharp.divisor
#print axioms Sharp.cost
#print axioms Sharp.flux_low
#print axioms Sharp.signs
#print axioms Sharp.removed
#print axioms Sharp.outstanding
#print axioms Wedge.strict_ge_nine
#print axioms strict_all_of_sharp

end VortexM2
