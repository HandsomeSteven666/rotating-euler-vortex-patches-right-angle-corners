import VortexM2.AucubaDrift370

namespace VortexM2.Aucuba

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem reduce370 : tiny 249 (reduced 3 7 false aux370 temp370) = true := by decide +kernel
theorem correct370 : Compact.tiny 131 (Compact.correct 3 7 tile370 temp370) = true := by decide +kernel

theorem fast370 : partitioned 3 7 false tile370 aux370 temp370 = true := by
  simp only [partitioned,Bool.and_eq_true]
  exact ⟨rfl,⟨⟨n370,lead370,cross370⟩,f370⟩,reduce370,correct370⟩

end VortexM2.Aucuba
