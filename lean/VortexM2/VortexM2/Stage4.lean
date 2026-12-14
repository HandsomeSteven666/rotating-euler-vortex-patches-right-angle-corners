import VortexM2.Stage3
import VortexM2.ContactClosure
import VortexM2.ParabolicWalls

/-! All-orders conditional entry. The root derivative and the constant cap
are now theorems. The contact signs and low-fold estimates listed here
remain proof obligations. -/
namespace VortexM2

def MiddleEstimates : Prop :=
  ∀ m : ℕ, 5 ≤ m → m ≤ 8 → Cell.Cells m ∧ Cell.Tail m

def ParabolicEstimates : Prop :=
  ∀ m : ℕ, 9 ≤ m → ∃ l u, Barrier.Slopes m l u

theorem high_of_contacts (middle : MiddleEstimates) (large : ParabolicEstimates) :
    HighInputs := by
  intro m hm
  rcases le_or_gt m 8 with h|h
  · obtain ⟨e,p⟩ := middle m hm h
    exact ⟨_,_,_,(Cell.closed hm h e p).inputs (by omega)⟩
  obtain ⟨l,u,e⟩ := large m h
  exact ⟨_,_,_,(Barrier.closed h e).inputs (by omega)⟩

theorem strict_all_of_local_bounds (r : Prefix.Rows) (nodes : Nodes.Inputs)
    (e3 : Low.Inputs3) (e4 : Low.Inputs4)
    (middle : MiddleEstimates) (large : ParabolicEstimates) :
    ∀ m : ℕ, 2 ≤ m → ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧
      (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_estimates r nodes e3 e4 (high_of_contacts middle large)

#check strict_all_of_local_bounds
#check Vertical.trans
#check Barrier.ceiling
#print Prefix.Rows
#print Nodes.Inputs
#print Low.Inputs3
#print Low.Inputs4
#print MiddleEstimates
#print Cell.Cells
#print Cell.Evidence
#print Cell.Mixed
#print Cell.Window
#print Cell.Tail
#print Cell.Minorant
#print Cell.Worked.Integrals
#print ParabolicEstimates
#print Barrier.Slopes
#print axioms strict_all_of_local_bounds
#print axioms high_of_contacts
#print axioms Vertical.trans
#print axioms Reflected.quotient
#print axioms Source.truncate
#print axioms Wall.cone
#print axioms Wall.targets
#print axioms Contact.cover
#print axioms Cell.Worked.parameters
#print axioms Cell.Worked.rounding
#print axioms Cell.worked_row
#print axioms Cell.mesh_ok
#print axioms Cell.tail_signs
#print axioms Cell.existence
#print axioms Panels.checked9
#print axioms Panels.checked10
#print axioms Panels.checked11
#print axioms Panels.checked12
#print axioms Panels.total
#print axioms Barrier.total12
#print axioms Barrier.ceiling
#print axioms Barrier.existence
#print axioms Nodes.regular_ok
#print axioms Nodes.endpoint_ok
#print axioms Sector.strict

end VortexM2
