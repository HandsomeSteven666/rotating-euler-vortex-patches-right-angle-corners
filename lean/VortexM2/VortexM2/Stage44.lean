import VortexM2.Stage43
import VortexM2.PrimitiveTrace

namespace VortexM2

theorem strict_all_of_primitives (hr : Primitive.Trace 2 Bridge.P2 initialNewtonProfile residualCap)
    (hb : Limit.Tests 2 Scalar.old Pivot.mix2 (423/500))
    (ht : Primitive.Trace 3 Bridge.P3 Solo.F (24/100000000000))
    (hz : Limit.Tests 3 Solo.F Pivot.mix3 (21/25)) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_flat ((Primitive.trace_iff (Or.inl rfl) _ _ _).mpr hr) hb
    ((Primitive.trace_iff (Or.inr rfl) _ _ _).mpr ht) hz m hm

#check strict_ge_four
#check strict_all_of_primitives
#check Primitive.plane_eq
#check Primitive.special_eq
#check Primitive.logs
#check Primitive.block_eq
#check Primitive.flux_col
#check Primitive.physical_eq
#check Primitive.total_eq
#check Primitive.area_eq
#check Primitive.model_eq
#check Primitive.trace_iff
#print Primitive.physical
#print Primitive.plane
#print Primitive.Bands
#print Primitive.model
#print Primitive.Check
#print Primitive.Trace
#print axioms Primitive.plane_eq
#print axioms Primitive.physical_eq
#print axioms Primitive.trace_iff
#print axioms strict_ge_four
#print axioms strict_all_of_primitives

end VortexM2
