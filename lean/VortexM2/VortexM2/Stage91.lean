import VortexM2.Stage90
import VortexM2.GradedCompressed

namespace VortexM2

theorem strict_all_of_graded
    (hr : Graded.Models 2 initialNewtonProfile Boxes.u2 (212/10^15) (2/10^17))
    (hb : Offset.Rows2)
    (ht : Graded.Models 3 Solo.F Boxes.u3 (238/10^12) (2/10^14))
    (hz : Offset.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_offset (Graded.transfer_two hr) hb (Graded.transfer_three ht) hz m hm

theorem strict_all_of_compressed
    (hr : Graded.Compressed 2 initialNewtonProfile Boxes.u2 (212/10^15) (2/10^17))
    (hb : Offset.Rows2)
    (ht : Graded.Compressed 3 Solo.F Boxes.u3 (238/10^12) (2/10^14))
    (hz : Offset.Rows3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) := by
  have h2 := Exchange.trace_two (Lens.models_two Boxes.close2N66 (Graded.compact_two hr)) Boxes.close2N66
  have h3 := Exchange.trace_three (Lens.models_three Boxes.close3N66 (Graded.compact_three ht)) Boxes.close3N66
  exact strict_all_of_span h2 (Offset.finish_two hb) h3 (Offset.finish_three h3 hz) m hm

#check strict_ge_four
#check Graded.identity
#check Graded.Envelope.error
#check Graded.quadrature
#check Graded.Models.transfer
#check Graded.workload_total
#check Graded.ratio
#check Graded.shape
#check Graded.coverage
#check Graded.interpolate
#check Graded.samples_from_envelopes
#check Graded.table_error
#check Graded.reduction
#check Graded.Compressed.transfer
#check strict_all_of_graded
#check strict_all_of_compressed
#print axioms strict_ge_four
#print axioms Graded.identity
#print axioms Graded.Envelope.error
#print axioms Graded.quadrature
#print axioms Graded.Models.transfer
#print axioms Graded.workload_total
#print axioms Graded.ratio
#print axioms Graded.shape
#print axioms Graded.coverage
#print axioms Graded.interpolate
#print axioms Graded.samples_from_envelopes
#print axioms Graded.table_error
#print axioms Graded.reduction
#print axioms Graded.Compressed.transfer
#print axioms strict_all_of_graded
#print axioms strict_all_of_compressed

end VortexM2
