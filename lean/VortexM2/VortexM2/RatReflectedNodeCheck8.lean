import VortexM2.RatReflectedTrace
namespace VortexM2
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem ratReflectedCheck8 : reflectedConditions (8 : Fin 32) := by decide +kernel
#print axioms ratReflectedCheck8
end VortexM2
