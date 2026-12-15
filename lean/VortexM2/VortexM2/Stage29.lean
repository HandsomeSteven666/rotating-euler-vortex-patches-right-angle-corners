import VortexM2.Stage28
import VortexM2.DozenTrace

namespace VortexM2

theorem strict_two_of_integrals (h : Ceiling.Exterior) (hr : Dozen.Trace)
    (hs : Dozen.Size) (hc : Dozen.Cost) (hb : Dozen.Bound) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch 2 G Ω :=
  Dozen.two h hs hc hb (Dozen.trace_iff.mp hr)

/-- All continuous operators and approximation functions are fixed explicitly.
The integral estimates below are still open. -/
theorem strict_all_of_integrals (h : Ceiling.Exterior) (hr : Dozen.Trace)
    (hs : Dozen.Size) (hc : Dozen.Cost) (hb : Dozen.Bound)
    (ht : Solo.Center) (hv : Solo.Size) (hz : Solo.Bound) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) := by
  rcases hm.eq_or_lt with rfl|h3
  · obtain ⟨G,Ω,hp⟩ := strict_two_of_integrals h hr hs hc hb
    exact ⟨G,Ω,hp,by omega⟩
  obtain ⟨G,Ω,hp,hq⟩ := strict_ge_three_of_rows (Solo.rows ht hv hz) m h3
  exact ⟨G,Ω,hp,fun h5 => hq (by omega)⟩

#check strict_ge_four
#check strict_two_of_integrals
#check strict_all_of_integrals
#check Dozen.trace_iff
#check Dozen.of_nodes
#check Dozen.layout
#check Dozen.hat_sum
#check Dozen.size_bound
#check Dozen.diagonal
#check Dozen.moment_eq
#check Dozen.error_eq
#check Dozen.recover
#check Dozen.rows
#check Solo.combine
#print Ceiling.Exterior
#print Dozen.Trace
#print Dozen.Size
#print Dozen.Cost
#print Dozen.Bound
#print Dozen.ratio
#print Dozen.v
#print Dozen.hat
#print Dozen.blend
#print Dozen.q
#print Dozen.moment
#print Dozen.defect
#print Solo.Center
#print LongArc.Exterior
#print Solo.Size
#print Solo.Bound
#print axioms Dozen.layout
#print axioms Dozen.trace_iff
#print axioms Dozen.recover
#print axioms strict_ge_four
#print axioms strict_two_of_integrals
#print axioms strict_all_of_integrals

end VortexM2
