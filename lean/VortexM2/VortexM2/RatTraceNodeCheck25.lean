import VortexM2.RatTraceConditions
namespace VortexM2
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem ratTraceNodeCheck25 : SourceTraceConditions (25 : Fin 32) := by decide +kernel
#print axioms ratTraceNodeCheck25
end VortexM2
