import VortexM2.RatReflectedTrace
namespace VortexM2
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem ratReflectedCheck28 : reflectedConditions (28 : Fin 32) := by decide +kernel
#print axioms ratReflectedCheck28
end VortexM2
