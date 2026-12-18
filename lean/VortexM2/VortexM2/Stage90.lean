import VortexM2.Stage89
import VortexM2.OffsetOperators

namespace VortexM2

theorem strict_all_of_offset
    (hr : ShortFit.Models 2 initialNewtonProfile Boxes.u2 (212/10^15) (2/10^17))
    (hb : Offset.Rows2)
    (ht : ShortFit.Models 3 Solo.F Boxes.u3 (238/10^12) (2/10^14))
    (hz : Offset.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) := by
  have h2 := Exchange.trace_two (ShortFit.models_two Boxes.close2N66 hr) Boxes.close2N66
  have h3 := Exchange.trace_three (ShortFit.models_three Boxes.close3N66 ht) Boxes.close3N66
  exact strict_all_of_span h2 (Offset.finish_two hb) h3 (Offset.finish_three h3 hz) m hm

#check strict_ge_four
#check Offset.gradient
#check Offset.shift
#check Offset.pair_shift
#check Offset.small
#check Offset.mass_two
#check Offset.mass_three
#check Offset.profile_eq
#check Offset.collect_moment
#check Offset.collect_remainder
#check Offset.sizes
#check Offset.stability
#check Offset.packed_check
#check Offset.packed_eq
#check Offset.near_mass
#check Offset.Samples2.checked
#check Offset.Samples3.checked
#check Offset.omit_origin
#check Offset.budgets
#check Offset.symmetry
#check Offset.Columns2.tail
#check Offset.Columns3.tail
#check Offset.finish_two
#check Offset.finish_three
#check strict_all_of_offset
#print axioms strict_ge_four
#print axioms Offset.gradient
#print axioms Offset.shift
#print axioms Offset.pair_shift
#print axioms Offset.small
#print axioms Offset.mass_two
#print axioms Offset.mass_three
#print axioms Offset.profile_eq
#print axioms Offset.collect_moment
#print axioms Offset.collect_remainder
#print axioms Offset.sizes
#print axioms Offset.stability
#print axioms Offset.packed_check
#print axioms Offset.packed_eq
#print axioms Offset.near_mass
#print axioms Offset.Samples2.checked
#print axioms Offset.Samples3.checked
#print axioms Offset.omit_origin
#print axioms Offset.budgets
#print axioms Offset.symmetry
#print axioms Offset.Columns2.tail
#print axioms Offset.Columns3.tail
#print axioms Offset.finish_two
#print axioms Offset.finish_three
#print axioms strict_all_of_offset

end VortexM2
