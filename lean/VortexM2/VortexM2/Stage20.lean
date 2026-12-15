import VortexM2.Stage19
import VortexM2.SixComplete

namespace VortexM2
namespace Six

theorem strict_ge_six (m : ℕ) (hm : 6 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ 1/4 < Ω := by
  rcases hm.eq_or_lt with h|h
  · subst m
    exact six
  exact Probe.strict_ge_seven m h

theorem outstanding : Sharp.count 5 = 488 := Sharp.rows5

theorem removed : Sharp.count 5 + 2365 = Sharp.count 5 + Sharp.count 6 := by
  rw [Sharp.rows6]

end Six

theorem strict_ge_five_of_six (cells : Sharp.Pending 5) (m : ℕ) (hm : 5 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ 1/4 < Ω := by
  rcases hm.eq_or_lt with h|h
  · subst m
    exact Sharp.existence (by decide) (by decide) cells
  exact Six.strict_ge_six m h

theorem strict_all_of_six (e2 : Ceiling.Two) (nodes : Nodes.Inputs)
    (e3 : Angle.Three) (e4 : Pole.Four) (cells : Sharp.Pending 5) :
    ∀ m : ℕ, 2 ≤ m → ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧
      (5 ≤ m → 1/4 < Ω) := by
  intro m hm
  rcases le_or_gt 5 m with hi|hi
  · obtain ⟨G,Ω,hg,hs⟩ := strict_ge_five_of_six cells m hi
    exact ⟨G,Ω,hg,fun _ => hs⟩
  have h : ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω := by
    by_cases h2 : m = 2
    · subst m
      exact Scalar.two e2.full.full nodes
    have a4 : Angle.Four := e4.full
    exact Low.strict34 e3.full.full.full.full.full a4.full.full.full.full.full m (by omega)
  obtain ⟨G,Ω,hg⟩ := h
  exact ⟨G,Ω,hg,fun h5 => (hi.not_le h5).elim⟩

#check Six.six
#check Six.strict_ge_six
#check strict_all_of_six
#check Six.fast
#check Six.candidate
#check Six.comparison
#check Six.outstanding
#check Sharp.rows6
#check Pole.strong4
#print Six.Comparison
#print Ceiling.Two
#print Ceiling.Exterior
#print Nodes.Inputs
#print Angle.Three
#print Pole.Four
#print Angle.Trace
#print Sharp.Pending
#print Sharp.divisor
#print axioms Six.strict_ge_six
#print axioms Six.six
#print axioms Six.six_of_comparison
#print axioms Six.comparison
#print axioms Six.fast
#print axioms Six.candidate
#print axioms Six.full
#print axioms Six.upper
#print axioms Six.lower
#print axioms Six.large
#print axioms Six.long_B
#print axioms Six.denominator
#print axioms Six.paired
#print axioms Six.front
#print axioms Six.bridge
#print axioms Six.back
#print axioms Six.end_cost
#print axioms Six.late_bound
#print axioms Six.early_int
#print axioms Six.late_int
#print axioms Six.before_mid
#print axioms Six.after_mid
#print axioms Six.outstanding
#print axioms Six.removed
#print axioms strict_ge_five_of_six
#print axioms strict_all_of_six

end VortexM2
