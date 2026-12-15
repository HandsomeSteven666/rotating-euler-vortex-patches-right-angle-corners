import VortexM2.Stage9
import VortexM2.ContactArcComplete

/-! The wall signs for 5 ≤ m ≤ 8 are uniform through 1/10000.
A record crossing this endpoint is still included in ExteriorCells. -/
namespace VortexM2

def ExteriorCells : Prop :=
  ∀ m : ℕ, 5 ≤ m → m ≤ 8 → ContactArc.Pending m

theorem strict_ge_five_of_exterior (cells : ExteriorCells) (m : ℕ) (hm : 5 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ 1/4 < Ω := by
  rcases le_or_gt m 8 with h|h
  · exact ContactArc.existence hm h (cells m hm h)
  exact Wedge.strict_ge_nine m h

theorem strict_all_of_contact_exterior (e2 : Corner.Two) (nodes : Nodes.Inputs)
    (e3 : Scalar.Three) (e4 : Scalar.Four) (cells : ExteriorCells) :
    ∀ m : ℕ, 2 ≤ m → ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧
      (5 ≤ m → 1/4 < Ω) := by
  intro m hm
  rcases le_or_gt 5 m with hi|hi
  · obtain ⟨G,Ω,hg,hs⟩ := strict_ge_five_of_exterior cells m hi
    exact ⟨G,Ω,hg,fun _ => hs⟩
  have h : ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω := by
    by_cases h2 : m = 2
    · subst m
      exact Scalar.two e2.full nodes
    exact Low.strict34 e3.full.full.full e4.full.full.full m (by omega)
  obtain ⟨G,Ω,hg⟩ := h
  exact ⟨G,Ω,hg,fun h5 => (hi.not_le h5).elim⟩

#check strict_all_of_contact_exterior
#check ContactArc.signs
#check ContactArc.strict_margin
#check ContactArc.outstanding
#print Corner.Two
#print Nodes.Inputs
#print Scalar.Three
#print Scalar.Four
#print ExteriorCells
#print ContactArc.Pending
#print axioms ContactArc.outstanding
#print axioms ContactArc.strict_margin
#print axioms ContactArc.signs
#print axioms ContactArc.existence
#print axioms Wedge.strict_ge_nine
#print axioms strict_ge_five_of_exterior
#print axioms strict_all_of_contact_exterior

end VortexM2
