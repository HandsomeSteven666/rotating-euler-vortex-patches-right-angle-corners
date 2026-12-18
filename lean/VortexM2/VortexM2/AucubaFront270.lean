import VortexM2.AucubaLink270

namespace VortexM2.Aucuba

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem f270r : Cedar.test (Ginkgo.bits 4) (Ginkgo.width 4) (slots 4) (2^(tol 7)) (middle 2 7 false aux270).r = true := by decide +kernel
theorem f270i : Cedar.test (Ginkgo.bits 4) (Ginkgo.width 4) (slots 4) (2^(tol 7)) (middle 2 7 false aux270).i = true := by decide +kernel
theorem f270 : tiny (tol 7) (middle 2 7 false aux270) = true := by
  rw [tiny,Bool.and_eq_true]
  exact ⟨f270r,f270i⟩

end VortexM2.Aucuba
