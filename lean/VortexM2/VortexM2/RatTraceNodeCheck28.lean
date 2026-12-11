import VortexM2.RatTraceConditions
namespace VortexM2
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem ratTraceNodeCheck28 : SourceTraceConditions (28 : Fin 32) := by decide +kernel
#print axioms ratTraceNodeCheck28
end VortexM2
