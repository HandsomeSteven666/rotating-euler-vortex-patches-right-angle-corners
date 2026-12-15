import VortexM2.Stage18
import VortexM2.ProbeComplete

namespace VortexM2
namespace Probe

theorem strict_ge_seven (m : ℕ) (hm : 7 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ 1/4 < Ω := by
  rcases hm.eq_or_lt with h|h
  · subst m
    exact seven
  exact Arch.strict_ge_eight m h

theorem outstanding : Sharp.count 5 + Sharp.count 6 = 2853 := by
  rw [Sharp.rows5,Sharp.rows6]

theorem removed : Sharp.count 5 + Sharp.count 6 + 1770 =
    Sharp.count 5 + Sharp.count 6 + Sharp.count 7 := by
  rw [Sharp.rows7]

end Probe

def ProbeCells : Prop := ∀ m : ℕ, 5 ≤ m → m ≤ 6 → Sharp.Pending m

theorem probe_cells_of_arch (cells : ArchCells) : ProbeCells :=
  fun m hm hu => cells m hm (by omega)

theorem strict_ge_five_of_probe (cells : ProbeCells) (m : ℕ) (hm : 5 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ 1/4 < Ω := by
  rcases le_or_gt 7 m with h|h
  · exact Probe.strict_ge_seven m h
  exact Sharp.existence hm (by omega) (cells m hm (by omega))

theorem strict_all_of_probe (e2 : Ceiling.Two) (nodes : Nodes.Inputs)
    (e3 : Angle.Three) (e4 : Pole.Four) (cells : ProbeCells) :
    ∀ m : ℕ, 2 ≤ m → ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧
      (5 ≤ m → 1/4 < Ω) := by
  intro m hm
  rcases le_or_gt 5 m with hi|hi
  · obtain ⟨G,Ω,hg,hs⟩ := strict_ge_five_of_probe cells m hi
    exact ⟨G,Ω,hg,fun _ => hs⟩
  have h : ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω := by
    by_cases h2 : m = 2
    · subst m
      exact Scalar.two e2.full.full nodes
    have a4 : Angle.Four := e4.full
    exact Low.strict34 e3.full.full.full.full.full a4.full.full.full.full.full m (by omega)
  obtain ⟨G,Ω,hg⟩ := h
  exact ⟨G,Ω,hg,fun h5 => (hi.not_le h5).elim⟩

#check Probe.seven
#check Probe.strict_ge_seven
#check strict_all_of_probe
#check Probe.fast
#check Probe.candidate
#check Probe.comparison
#check Probe.outstanding
#check Sharp.rows7
#check Pole.strong4
#print Probe.Comparison
#print Ceiling.Two
#print Ceiling.Exterior
#print Nodes.Inputs
#print Angle.Three
#print Pole.Four
#print Angle.Trace
#print ProbeCells
#print Sharp.Pending
#print Sharp.divisor
#print axioms Probe.strict_ge_seven
#print axioms Probe.seven
#print axioms Probe.seven_of_comparison
#print axioms Probe.comparison
#print axioms Probe.fast
#print axioms Probe.candidate
#print axioms Probe.continuous_pinned
#print axioms Probe.full
#print axioms Probe.enough
#print axioms Probe.nonpos
#print axioms Probe.offset_total
#print axioms Probe.mid_compare
#print axioms Probe.angular
#print axioms Probe.before_mid
#print axioms Probe.outstanding
#print axioms Probe.removed
#print axioms strict_all_of_probe

end VortexM2
