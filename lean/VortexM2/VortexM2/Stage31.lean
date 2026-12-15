import VortexM2.Stage30
import VortexM2.DescentTwo

namespace VortexM2

/-- Neither low order needs a separate integral norm bound for the correction.
Only the two diagonal, two residual and two scalar defect bounds remain. -/
theorem strict_all_of_descent (h : Ceiling.Exterior) (hr : Dozen.Trace)
    (hb : Dozen.Bound) (ht : Solo.Center) (hz : Solo.Bound)
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) := by
  rcases hm.eq_or_lt with rfl|h3
  · obtain ⟨G,Ω,hp⟩ := Descent.two h hr hb
    exact ⟨G,Ω,hp,by omega⟩
  rcases Nat.eq_or_lt_of_le (show 3 ≤ m from h3) with rfl|h4
  · obtain ⟨G,Ω,hp⟩ := Gram.three ht hz
    exact ⟨G,Ω,hp,by omega⟩
  obtain ⟨G,Ω,hp,hs⟩ := strict_ge_four m h4
  exact ⟨G,Ω,hp,fun _ => hs⟩

#check strict_ge_four
#check strict_all_of_descent
#check Descent.two
#check Gram.three
#check Descent.minimum
#check Descent.direction
#check Descent.step
#check Descent.root
#check Descent.local_cap
#check Descent.patch
#print Ceiling.Exterior
#print Dozen.Trace
#print Dozen.Bound
#print Solo.Center
#print LongArc.Exterior
#print Solo.Bound
#print axioms Descent.minimum
#print axioms Descent.two
#print axioms Gram.three
#print axioms strict_ge_four
#print axioms strict_all_of_descent

end VortexM2
