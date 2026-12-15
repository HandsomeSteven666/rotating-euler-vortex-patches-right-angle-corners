import VortexM2.Stage17
import VortexM2.ArchHigh

namespace VortexM2
namespace Arch

theorem strict_ge_eight (m : ℕ) (hm : 8 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ 1/4 < Ω := by
  rcases hm.eq_or_lt with h|h
  · subst m
    exact eight
  exact Wedge.strict_ge_nine m h

theorem outstanding : Sharp.count 5 + Sharp.count 6 + Sharp.count 7 = 4623 := by
  rw [Sharp.rows5,Sharp.rows6,Sharp.rows7]

theorem removed : Sharp.count 5 + Sharp.count 6 + Sharp.count 7 + 1201 =
    Sharp.count 5 + Sharp.count 6 + Sharp.count 7 + Sharp.count 8 := by
  rw [Sharp.rows8]

end Arch

def ArchCells : Prop := ∀ m : ℕ, 5 ≤ m → m ≤ 7 → Sharp.Pending m

theorem arch_cells_of_sharp (cells : SharpCells) : ArchCells :=
  fun m hm hu => cells m hm (by omega)

theorem strict_ge_five_of_arch (cells : ArchCells) (m : ℕ) (hm : 5 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ 1/4 < Ω := by
  rcases le_or_gt 8 m with h|h
  · exact Arch.strict_ge_eight m h
  exact Sharp.existence hm (by omega) (cells m hm (by omega))

theorem strict_all_of_arch (e2 : Ceiling.Two) (nodes : Nodes.Inputs)
    (e3 : Angle.Three) (e4 : Pole.Four) (cells : ArchCells) :
    ∀ m : ℕ, 2 ≤ m → ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧
      (5 ≤ m → 1/4 < Ω) := by
  intro m hm
  rcases le_or_gt 5 m with hi|hi
  · obtain ⟨G,Ω,hg,hs⟩ := strict_ge_five_of_arch cells m hi
    exact ⟨G,Ω,hg,fun _ => hs⟩
  have h : ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω := by
    by_cases h2 : m = 2
    · subst m
      exact Scalar.two e2.full.full nodes
    have a4 : Angle.Four := e4.full
    exact Low.strict34 e3.full.full.full.full.full a4.full.full.full.full.full m (by omega)
  obtain ⟨G,Ω,hg⟩ := h
  exact ⟨G,Ω,hg,fun h5 => (hi.not_le h5).elim⟩

#check Arch.eight
#check Arch.strict_ge_eight
#check strict_all_of_arch
#check Arch.low_case
#check Arch.high_case
#check Arch.outstanding
#check Sharp.rows8
#check Pole.strong4
#print Arch.Test
#print Ceiling.Two
#print Ceiling.Exterior
#print Nodes.Inputs
#print Angle.Three
#print Pole.Four
#print Angle.Trace
#print ArchCells
#print Sharp.Pending
#print Sharp.divisor
#print axioms Arch.solve
#print axioms Arch.fast
#print axioms Arch.total
#print axioms Arch.low_case
#print axioms Arch.high_case
#print axioms Arch.checked
#print axioms Arch.eight
#print axioms Arch.strict_ge_eight
#print axioms Arch.outstanding
#print axioms strict_all_of_arch

end VortexM2
