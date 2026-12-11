import VortexM2.RatReflectedTrace
namespace VortexM2
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem ratReflectedCheck4 : reflectedConditions (4 : Fin 32) := by decide +kernel
#print axioms ratReflectedCheck4
end VortexM2
