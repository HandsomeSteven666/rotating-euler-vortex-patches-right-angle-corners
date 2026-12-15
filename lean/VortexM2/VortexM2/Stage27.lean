import VortexM2.Stage26
import VortexM2.RankRows

namespace VortexM2

theorem strict_ge_three_of_rows (e3 : Rank.ThreeRows) (m : ℕ) (hm : 3 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (4 ≤ m → 1/4 < Ω) := by
  rcases hm.eq_or_lt with rfl|h
  · obtain ⟨G,Ω,hp⟩ := Rank.three e3.full
    exact ⟨G,Ω,hp,by omega⟩
  obtain ⟨G,Ω,hp,hs⟩ := strict_ge_four m h
  exact ⟨G,Ω,hp,fun _ => hs⟩

theorem strict_all_of_rows (e2 : Rank.TwoRows) (nodes : Nodes.Inputs) (e3 : Rank.ThreeRows)
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) := by
  rcases hm.eq_or_lt with rfl|h
  · obtain ⟨G,Ω,hp⟩ := Rank.two e2.full nodes
    exact ⟨G,Ω,hp,by omega⟩
  obtain ⟨G,Ω,hp,hs⟩ := strict_ge_three_of_rows e3 m h
  exact ⟨G,Ω,hp,fun ha => hs (by omega)⟩

#check strict_ge_four
#check strict_ge_three_of_rows
#check strict_all_of_rows
#check Rank.solve_two
#check Rank.three_estimate
#check Rank.Approx.inverse
#check Rank.dual_mass
#check Rank.Test.approx
#print Rank.TwoRows
#print Nodes.Inputs
#print Ceiling.Exterior
#print Rank.ThreeRows
#print LongArc.Exterior
#print Rank.Test
#print Rank.Mass
#print Rank.Factors
#print Rank.Factors.kernel
#print Rank.Factors.error
#print Rank.Factors.coeff
#print Rank.mix
#print Rank.Approx
#print axioms strict_ge_four
#print axioms strict_ge_three_of_rows
#print axioms strict_all_of_rows

end VortexM2
