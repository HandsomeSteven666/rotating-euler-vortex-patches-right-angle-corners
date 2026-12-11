import VortexM2.RatTraceConditions
namespace VortexM2
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem ratTraceNodeCheck4 : SourceTraceConditions (4 : Fin 32) := by decide +kernel
#print axioms ratTraceNodeCheck4
end VortexM2
