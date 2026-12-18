import VortexM2.AucubaLink371

namespace VortexM2.Aucuba

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem f371r : Cedar.test (Ginkgo.bits 4) (Ginkgo.width 4) (slots 4) (2^(tol 7)) (middle 3 7 true aux371).r = true := by decide +kernel
theorem f371i : Cedar.test (Ginkgo.bits 4) (Ginkgo.width 4) (slots 4) (2^(tol 7)) (middle 3 7 true aux371).i = true := by decide +kernel
theorem f371 : tiny (tol 7) (middle 3 7 true aux371) = true := by
  rw [tiny,Bool.and_eq_true]
  exact ⟨f371r,f371i⟩

end VortexM2.Aucuba
