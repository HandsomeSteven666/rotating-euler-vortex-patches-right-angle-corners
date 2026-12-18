import VortexM2.AucubaLink271

namespace VortexM2.Aucuba

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem f271r : Cedar.test (Ginkgo.bits 4) (Ginkgo.width 4) (slots 4) (2^(tol 7)) (middle 2 7 true aux271).r = true := by decide +kernel
theorem f271i : Cedar.test (Ginkgo.bits 4) (Ginkgo.width 4) (slots 4) (2^(tol 7)) (middle 2 7 true aux271).i = true := by decide +kernel
theorem f271 : tiny (tol 7) (middle 2 7 true aux271) = true := by
  rw [tiny,Bool.and_eq_true]
  exact ⟨f271r,f271i⟩

end VortexM2.Aucuba
