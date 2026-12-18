import VortexM2.AucubaDrift271

namespace VortexM2.Aucuba

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem reduce271 : tiny 249 (reduced 2 7 true aux271 temp271) = true := by decide +kernel
theorem correct271 : Compact.tiny 131 (Compact.correct 2 7 tile271 temp271) = true := by decide +kernel

theorem fast271 : partitioned 2 7 true tile271 aux271 temp271 = true := by
  simp only [partitioned,Bool.and_eq_true]
  exact ⟨rfl,⟨⟨n271,lead271,cross271⟩,f271⟩,reduce271,correct271⟩

end VortexM2.Aucuba
