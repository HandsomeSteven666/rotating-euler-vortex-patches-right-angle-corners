import VortexM2.RatReflectedTrace
namespace VortexM2
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem ratReflectedCheck17 : reflectedConditions (17 : Fin 32) := by decide +kernel
#print axioms ratReflectedCheck17
end VortexM2
