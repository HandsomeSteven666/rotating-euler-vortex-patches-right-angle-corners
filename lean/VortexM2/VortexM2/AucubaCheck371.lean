import VortexM2.AucubaDrift371

namespace VortexM2.Aucuba

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem reduce371 : tiny 249 (reduced 3 7 true aux371 temp371) = true := by decide +kernel
theorem correct371 : Compact.tiny 131 (Compact.correct 3 7 tile371 temp371) = true := by decide +kernel

theorem fast371 : partitioned 3 7 true tile371 aux371 temp371 = true := by
  simp only [partitioned,Bool.and_eq_true]
  exact ⟨rfl,⟨⟨n371,lead371,cross371⟩,f371⟩,reduce371,correct371⟩

end VortexM2.Aucuba
