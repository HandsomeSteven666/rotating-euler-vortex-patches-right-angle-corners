import VortexM2.AucubaDrift270

namespace VortexM2.Aucuba

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem reduce270 : tiny 249 (reduced 2 7 false aux270 temp270) = true := by decide +kernel
theorem correct270 : Compact.tiny 131 (Compact.correct 2 7 tile270 temp270) = true := by decide +kernel

theorem fast270 : partitioned 2 7 false tile270 aux270 temp270 = true := by
  simp only [partitioned,Bool.and_eq_true]
  exact ⟨rfl,⟨⟨n270,lead270,cross270⟩,f270⟩,reduce270,correct270⟩

end VortexM2.Aucuba
