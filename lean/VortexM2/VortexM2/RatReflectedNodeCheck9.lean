import VortexM2.RatReflectedTrace
namespace VortexM2
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem ratReflectedCheck9 : reflectedConditions (9 : Fin 32) := by decide +kernel
#print axioms ratReflectedCheck9
end VortexM2
