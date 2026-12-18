import VortexM2.AucubaLink370

namespace VortexM2.Aucuba

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem f370r : Cedar.test (Ginkgo.bits 4) (Ginkgo.width 4) (slots 4) (2^(tol 7)) (middle 3 7 false aux370).r = true := by decide +kernel
theorem f370i : Cedar.test (Ginkgo.bits 4) (Ginkgo.width 4) (slots 4) (2^(tol 7)) (middle 3 7 false aux370).i = true := by decide +kernel
theorem f370 : tiny (tol 7) (middle 3 7 false aux370) = true := by
  rw [tiny,Bool.and_eq_true]
  exact ⟨f370r,f370i⟩

end VortexM2.Aucuba
