import VortexM2.RatTraceConditions
namespace VortexM2
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem ratTraceNodeCheck10 : SourceTraceConditions (10 : Fin 32) := by decide +kernel
#print axioms ratTraceNodeCheck10
end VortexM2
