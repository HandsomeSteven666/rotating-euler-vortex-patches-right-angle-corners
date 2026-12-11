import VortexM2.RatTraceConditions
namespace VortexM2
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem ratTraceNodeCheck9 : SourceTraceConditions (9 : Fin 32) := by decide +kernel
#print axioms ratTraceNodeCheck9
end VortexM2
