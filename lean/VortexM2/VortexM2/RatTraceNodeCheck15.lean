import VortexM2.RatTraceConditions
namespace VortexM2
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem ratTraceNodeCheck15 : SourceTraceConditions (15 : Fin 32) := by decide +kernel
#print axioms ratTraceNodeCheck15
end VortexM2
